-- Prove2me | solution 1 for DynApproxIdx.Main.weighted_errata_rank_trace
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:29:12.683521+00:00
-- url     : https://prove2.me/submissions/ab8bd389-e593-424d-ba4b-65b7c8b1f32d

import Definitions.hex_c8.hex_d7.Def_DynApproxIdx_Main_ErrataRankTrace
open DynApproxIdx.Main.WeightedGroups

private theorem mass_cons (x : Item) (xs : List Item) : mass (x::xs) = x.2+mass xs := by simp [mass]
private theorem mass_cat (xs ys : List Item) : mass (xs++ys)=mass xs+mass ys := by simp [mass]

private theorem split_ok (xs : List Item) (q : ℕ) (hq : q < mass xs) :
    ∃ a t b, split xs q=(a,some t,b) ∧ xs=a++t::b ∧ mass a ≤ q ∧ q < mass a+t.2 := by
  induction xs generalizing q with
  | nil => simp [mass] at hq
  | cons x xs ih =>
    rw [mass_cons] at hq
    by_cases h : q<x.2
    · exact ⟨[],x,xs,by simp [split,h],rfl,by simp [mass],by simpa [mass] using h⟩
    · obtain ⟨a,t,b,e,parts,le,lt⟩ := ih (q-x.2) (by omega)
      exact ⟨x::a,t,b,by simp [split,h,e],by rw [parts];rfl,by rw [mass_cons];omega,by rw [mass_cons];omega⟩

private def balanced : Tree → Prop
  | .empty => True
  | .node a t b =>
    let w := mass (contents a)+t.2+mass (contents b)
    2*mass (contents a) ≤ w ∧ 2*mass (contents b) ≤ w ∧ balanced a ∧ balanced b

private theorem construct (f : ℕ) (xs : List Item) (pos : ∀ x∈xs, 0<x.2) (cap : mass xs < 2^f) :
    contents (build f xs)=xs ∧ balanced (build f xs) := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl,trivial⟩
    | cons x xs => have p := pos x (.head _);rw [mass_cons,pow_zero] at cap;omega
  | succ f ih =>
    by_cases h : xs=[]
    · subst xs;exact ⟨rfl,trivial⟩
    · have hp : 0 < mass xs := by
        cases xs with
        | nil => contradiction
        | cons x xs => have p := pos x (.head _);rw [mass_cons];omega
      obtain ⟨a,t,b,e,parts,le,lt⟩ := split_ok xs (mass xs/2) (by omega)
      have mw : mass xs = mass a+t.2+mass b := by conv_lhs => rw [parts,mass_cat,mass_cons,←Nat.add_assoc]
      have al : 2*mass a ≤ mass xs := by omega
      have bl : 2*mass b ≤ mass xs := by omega
      rw [pow_succ] at cap
      obtain ⟨ae,ag⟩ := ih a (fun x mem => pos x (parts ▸ List.mem_append_left _ mem)) (by omega)
      obtain ⟨be,bg⟩ := ih b (fun x mem => pos x (parts ▸ List.mem_append_right _ (.tail _ mem))) (by omega)
      simp only [build,e,contents,balanced,ae,be,←mw]
      exact ⟨by simpa using parts.symm,al,bl,ag,bg⟩

open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.ErrataRankTrace

private theorem traced (q : ℕ) (tr : Tree) (bal : balanced tr) :
    ((emitted q tr).flatten).Perm ((route q tr).lower ++ (route q tr).upper) ∧
    (emitted q tr).length=(route q tr).steps ∧ (visited q tr).length=(route q tr).steps ∧
    (∀ i (h : i < (emitted q tr).length), (emitted q tr)[i].length ≤ 2 ∧
      ∀ p∈(emitted q tr)[i], mass (members p) ≤ (visited q tr)[i]?.getD 0) ∧
    (∀ i (h : i < (visited q tr).length), (visited q tr)[i]*2^i ≤ mass (contents tr)) ∧
    (∀ i (h : i+1 < (visited q tr).length), 2*(visited q tr)[i+1] ≤ (visited q tr)[i]) := by
  induction tr with
  | empty => simp [emitted,visited,route]
  | node a t b ihL ihR =>
    obtain ⟨al,bl,ag,bg⟩ := bal
    obtain ⟨lp,ln,lm,lg,lb,ls⟩ := ihL ag
    obtain ⟨rp,rn,rm,rg,rb,rs⟩ := ihR bg
    have mw : mass (contents (.node a t b))=mass (contents a)+t.2+mass (contents b) := by
      simp [contents,mass,Nat.add_assoc]
    have first (u : Tree) : (visited q u)[0]?.getD 0 ≤ mass (contents u) := by cases u <;> simp [visited,mass]
    by_cases h : q < t.1
    · simp only [emitted,visited,route,if_pos h,List.flatten_cons,List.length_cons,ln,lm]
      refine ⟨?_,trivial,trivial,?_,?_,?_⟩
      · exact (lp.append_left _).trans (by simpa only [List.append_assoc] using
          (List.perm_append_comm (l₁:=[Piece.one t,Piece.sub b]) (l₂:=(route q a).lower++(route q a).upper)))
      · intro i hi
        cases i with
        | zero =>
          refine ⟨by change 2 ≤ 2;exact le_rfl,?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl|hp
          · change mass [t] ≤ mass (contents (.node a t b));rw [mw];simp [mass] <;> omega
          · obtain rfl := List.mem_singleton.mp hp;simp [members,mw] <;> omega
        | succ i => exact lg i (by simpa [←ln] using hi)
      · intro i hi
        cases i with
        | zero => simp
        | succ i =>
          change (visited q a)[i] * 2^(i+1) ≤ _
          rw [pow_succ,←Nat.mul_assoc,mw]
          have := lb i (by simpa [←lm] using hi);omega
      · intro i hi
        cases i with
        | zero =>
          have nz : 0 < (visited q a).length := by simpa [lm] using hi
          have := first a;rw [List.getElem?_eq_getElem nz] at this
          change 2*(visited q a)[0] ≤ mass (contents (.node a t b))
          rw [mw];simp only [Option.getD_some] at this;omega
        | succ i => exact ls i (by simpa [←lm] using hi)
    · by_cases j : t.1 < q
      · simp only [emitted,visited,route,if_neg h,if_pos j,List.flatten_cons,List.length_cons,rn,rm]
        refine ⟨?_,trivial,trivial,?_,?_,?_⟩
        · simpa only [List.append_assoc] using rp.append_left [Piece.sub a,Piece.one t]
        · intro i hi
          cases i with
          | zero =>
            refine ⟨by change 2 ≤ 2;exact le_rfl,?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl|hp
            · simp [members,mw] <;> omega
            · obtain rfl := List.mem_singleton.mp hp;change mass [t] ≤ mass (contents (.node a t b));rw [mw];simp [mass] <;> omega
          | succ i => exact rg i (by simpa [←rn] using hi)
        · intro i hi
          cases i with
          | zero => simp
          | succ i =>
            change (visited q b)[i] * 2^(i+1) ≤ _
            rw [pow_succ,←Nat.mul_assoc,mw]
            have := rb i (by simpa [←rm] using hi);omega
        · intro i hi
          cases i with
          | zero =>
            have nz : 0 < (visited q b).length := by simpa [rm] using hi
            have := first b;rw [List.getElem?_eq_getElem nz] at this
            change 2*(visited q b)[0] ≤ mass (contents (.node a t b))
            rw [mw];simp only [Option.getD_some] at this;omega
          | succ i => exact rs i (by simpa [←rm] using hi)
      · simp only [emitted,visited,route,if_neg h,if_neg j,List.length_singleton]
        refine ⟨by simp,trivial,trivial,?_,?_,?_⟩
        · intro i hi
          obtain rfl : i=0 := by omega
          refine ⟨by change 2 ≤ 2;exact le_rfl,?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl|hp
          · simp [members,mw] <;> omega
          · obtain rfl := List.mem_singleton.mp hp;simp [members,mw] <;> omega
        · intro i hi
          obtain rfl : i=0 := by omega
          change mass (contents (.node a t b))*1 ≤ _
          simp
        · omega

theorem solution (xs : List Item) (pos : ∀ x∈xs, 0 < x.2) (q : ℕ) :
    let tr := build (Nat.log 2 (mass xs)+1) xs
    ((emitted q tr).flatten).Perm ((route q tr).lower ++ (route q tr).upper) ∧
    (emitted q tr).length=(route q tr).steps ∧ (visited q tr).length=(route q tr).steps ∧
    (∀ i (h : i < (emitted q tr).length), (emitted q tr)[i].length ≤ 2 ∧
      ∀ p∈(emitted q tr)[i], mass (members p) ≤ (visited q tr)[i]?.getD 0) ∧
    (∀ i (h : i < (visited q tr).length), (visited q tr)[i]*2^i ≤ mass xs) ∧
    (∀ i (h : i+1 < (visited q tr).length), 2*(visited q tr)[i+1] ≤ (visited q tr)[i]) := by
  obtain ⟨e,bal⟩ := construct _ xs pos (Nat.lt_pow_succ_log_self (by decide) _)
  simpa only [e] using traced q _ bal
