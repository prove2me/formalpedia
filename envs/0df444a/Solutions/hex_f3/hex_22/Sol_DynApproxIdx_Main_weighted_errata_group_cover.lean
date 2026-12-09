-- Prove2me | solution 1 for DynApproxIdx.Main.weighted_errata_group_cover
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:51:40.230824+00:00
-- url     : https://prove2.me/submissions/f26467bc-7332-4031-b8e9-6d3967930c47

import Definitions.hex_6d.hex_7e.Def_DynApproxIdx_Main_WeightedErrataGroups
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

private theorem depth_order (t : Tree) : (depths t).map Prod.fst=contents t := by
  induction t with
  | empty => rfl
  | node a t b ha hb =>
    simp only [contents,depths,List.map_append,List.map_map,List.map_singleton]
    change (depths a).map Prod.fst ++ [t] ++ (depths b).map Prod.fst = _
    rw [ha,hb]

private theorem depth_weight (t : Tree) (bal : balanced t) :
    ∀ z∈depths t, z.1.2*2^z.2 ≤ mass (contents t) := by
  induction t with
  | empty => simp [depths]
  | node a t b ha hb =>
    obtain ⟨al,bl,ag,bg⟩ := bal
    intro z hz
    simp only [depths,List.mem_append,List.mem_map,List.mem_singleton] at hz
    simp only [contents,mass_cat,show mass [t]=t.2 by simp [mass]]
    rcases hz with (h|rfl)|h
    · obtain ⟨y,mem,rfl⟩ := h
      change y.1.2*2^(y.2+1) ≤ _
      rw [pow_succ,←Nat.mul_assoc]
      have := ha ag y mem
      omega
    · change t.2*2^0 ≤ _
      simp only [pow_zero,Nat.mul_one];omega
    · obtain ⟨y,mem,rfl⟩ := h
      change y.1.2*2^(y.2+1) ≤ _
      rw [pow_succ,←Nat.mul_assoc]
      have := hb bg y mem
      omega

private theorem prefix_cost (tree : Tree) (bal : balanced tree) (i : ℕ) (hi : i < (contents tree).length) :
    (before tree i).flatten = (contents tree).take i ∧
    ∃ d : ℕ, (before tree i).length ≤ 2*d+1 ∧ (contents tree)[i].2*2^d ≤ mass (contents tree) := by
  induction tree generalizing i with
  | empty => simp [contents] at hi
  | node a t b ha hb =>
    obtain ⟨al,bl,ag,bg⟩ := bal
    have parts : contents (.node a t b)=contents a ++ t :: contents b := by simp [contents]
    have mw : mass (contents (.node a t b))=mass (contents a)+t.2+mass (contents b) := by
      rw [parts,mass_cat,mass_cons,Nat.add_assoc]
    simp only [before]
    by_cases h : i < (contents a).length
    · simp only [h,if_true]
      obtain ⟨eq,d,len,weight⟩ := ha ag i h
      refine ⟨by rw [eq,parts,List.take_append_of_le_length h.le],d+1,by omega,?_⟩
      simp only [parts,List.getElem_append_left h,pow_succ,←Nat.mul_assoc,mass_cat,mass_cons]
      omega
    · simp only [h,if_false]
      by_cases he : i=(contents a).length
      · subst i
        simp only [if_true,List.flatten_singleton,List.length_singleton]
        refine ⟨by simp [parts],0,by decide,?_⟩
        simp [parts,mass_cat,mass_cons];omega
      · simp only [he,if_false]
        let j := i-(contents a).length-1
        have bnd : j < (contents b).length := by simp [parts] at hi;dsimp [j];omega
        obtain ⟨eq,d,len,weight⟩ := hb bg j bnd
        have off : i=(contents a).length+(j+1) := by dsimp [j];omega
        refine ⟨?_,d+1,?_,?_⟩
        · change ([contents a,[t]] ++ before b j).flatten = _
          rw [List.flatten_append,eq,parts]
          conv_rhs => rw [off,List.take_append]
          simp [List.take_of_length_le]
        · change ([contents a,[t]] ++ before b j).length ≤ _
          simp only [List.length_append,List.length_cons,List.length_nil];omega
        · rw [mw]
          simp only [parts,List.getElem_append_right (Nat.le_of_not_gt h)]
          have sh : i-(contents a).length=j+1 := by omega
          simp only [sh,List.getElem_cons_succ,pow_succ,←Nat.mul_assoc]
          omega

theorem solution (xs : List Item) (pos : ∀ x∈xs, 0<x.2) :
    let t := build (Nat.log 2 (mass xs)+1) xs
    contents t=xs ∧ (depths t).map Prod.fst=xs ∧
    (∀ z∈depths t, z.1.2*2^z.2 ≤ mass xs) ∧
    ∀ i (hi : i<xs.length), (before t i).flatten=xs.take i ∧
      ∃ d : ℕ, (before t i).length ≤ 2*d+1 ∧ xs[i].2*2^d ≤ mass xs := by
  dsimp only
  let t := build (Nat.log 2 (mass xs)+1) xs
  obtain ⟨eq,bal⟩ := construct (Nat.log 2 (mass xs)+1) xs pos (Nat.lt_pow_succ_log_self (by decide) _)
  refine ⟨eq,(depth_order t).trans eq,?_,?_⟩
  · intro z hz
    simpa only [eq] using depth_weight _ bal z hz
  · intro i hi
    have tbound : i < (contents t).length := by simpa only [t,eq] using hi
    simpa only [t,eq] using prefix_cost t bal i tbound
