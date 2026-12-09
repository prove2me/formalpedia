-- Prove2me | solution 1 for DynApproxIdx.Main.amortize_batched_errata_queries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:42:56.019115+00:00
-- url     : https://prove2.me/submissions/5334d9b7-d065-40c4-81f6-a1b31f53b788

import Definitions.hex_9d.hex_91.Def_DynApproxIdx_Main_ErrataSpine
import Theorems.hex_11.hex_aa.Thm_DynApproxIdx_Main_charge_weighted_errata_payloads
import Theorems.hex_43.hex_2f.Thm_DynApproxIdx_Main_weighted_errata_payload_sizes
open DynApproxIdx.Main ErrataDivergence BatchedErrata ErrataBuckets GroupRouting WeightedGroups ErrataRankCharge ErrataSpine

private theorem res_mono (F : ℕ → ℕ) : Monotone (reserve F) :=
  fun _ _ hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (by simp)

private theorem more (F : ℕ → ℕ) {W V D : ℕ} (h : W≤V) :
    allowance F W D ≤ allowance F V D :=
  Nat.sub_le_sub_right (res_mono _ (Nat.succ_le_succ (Nat.log_mono_right h))) _

private theorem allowance_pos (F : ℕ → ℕ) (mono : Monotone F) {D W : ℕ} (hd : D≤W) :
    F (rank W) ≤ allowance F W D := by
  let G := fun j => F (j+2)
  have l := res_mono G (show rank D ≤ rank W from Nat.log_mono_right hd)
  have step : reserve G (rank W+1)=reserve G (rank W)+G (rank W) := Finset.sum_range_succ ..
  have m : F (rank W) ≤ G (rank W) := mono (by omega)
  change _ ≤ reserve G (rank W+1) - reserve G (rank D)
  omega

private theorem payload_bound (xs : List Entry) (tag : Entry → ℕ) (q D : ℕ)
    (F : ℕ → ℕ) (mon : Monotone F)
    (hc : D=0 ∨ ∃ a∈(splitAt (bins tag xs) q).equal.toList, D≤(contentsOf (bins tag xs) a.1).length) :
    let bs := bins tag xs
    let h := splitAt bs q
    ((payloads bs h.lower ++ payloads bs h.upper).map (charge F)).sum ≤ 2*allowance F xs.length D := by
  have bound := charge_weighted_errata_payloads xs tag q D F mon hc
  unfold allowance;omega

private theorem eq_size (xs : List Entry) (tag : Entry → ℕ) (q : ℕ)
    (i : Item) (h : i∈(splitAt (bins tag xs) q).equal.toList) :
    (contentsOf (bins tag xs) i.1).length ≤ xs.length := by
  obtain ⟨_,_,_,mid,_⟩ := weighted_errata_payload_sizes xs tag q
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (mid i h)

private theorem wc (F : ℕ → ℕ) (a b : List Call) : work F (a++b)=work F a+work F b := by simp [work]
private theorem bound_flat {α : Type} (ls : List α) (g : α → List Call) (f : α → ℕ) (F : ℕ → ℕ)
    (k : ℕ) (h : ∀ a, work F (g a)≤k*f a) :
    work F (ls.flatMap g) ≤ k*(ls.map f).sum := by
  induction ls with
  | nil => simp [work]
  | cons a ls ih =>
    simp only [List.flatMap_cons,wc,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h a) ih

private theorem transform_small (db : List Entry) (f : Word → List Word) (k : ℕ)
    (small : ∀ w,(f w).length≤k) : (transform f db).length ≤ k*db.length := by
  induction db with
  | nil => simp [transform]
  | cons e es ih =>
    change (((f e.2).map (fun w => (e.1,w)))++transform f es).length ≤ _
    simp only [List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
    have := small e.2;omega

private theorem copied (r : Word) (db : List Entry) :
    (transform (copies r) db).length≤3*db.length := by
  apply transform_small
  intro w;unfold copies;dsimp only;split <;> simp
private theorem tailed (db : List Entry) : (transform tails db).length ≤ db.length := by
  simpa using transform_small db tails 1 (by intro w;cases w <;> simp [tails])
private theorem actual (F : ℕ → ℕ) (mon : Monotone F) (db xs : List Entry)
    (le : xs.length ≤ 3*db.length) : F (rank xs.length)≤charge F db := mon (Nat.log_mono_right le)

private theorem constant_sum {α : Type} (ls : List α) (z : ℕ) :
    (ls.map (fun _ => z)).sum = ls.length*z := by induction ls <;> simp_all [Nat.succ_mul,Nat.add_comm]
private theorem cost_early (F : ℕ → ℕ) (mon : Monotone F) (r p : Word) (db : List Entry) :
    work F [early r p db] ≤ 3*charge F db := by
  have h := actual F mon db _ (copied r db)
  simp [work,early,score];omega
private theorem cost_late (F : ℕ → ℕ) (mon : Monotone F) (r p : Word) (db : List Entry) :
    work F (late r p db)≤3*charge F db := by
  have small := actual F mon db db (by omega)
  unfold late
  split
  · simp [work,score];omega
  · have size : (patterns r p).length≤3 := by unfold patterns;dsimp only;split <;> simp
    simp only [work,List.map_map,Function.comp_def,score,constant_sum]
    exact Nat.mul_le_mul size small
private theorem cost_other (F : ℕ → ℕ) (mon : Monotone F) (x : ℕ) (ps : Word) (db : List Entry) :
    work F (other x ps db) ≤ 3*charge F db := by
  have a := actual F mon db db (by omega)
  have b := actual F mon db _ ((tailed db).trans (by omega))
  simp [work,other,score];omega

private theorem early_none (r p : Word) (gs : List (List Entry)) :
    ((gs.map (early r p)).filterMap continuing)=[] := by simp [early,List.filterMap_map,Function.comp_def,continuing]
private theorem late_none (r p : Word) (gs : List (List Entry)) :
    ((gs.flatMap (late r p)).filterMap continuing)=[] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.filterMap_append,ih,List.append_nil]
    unfold late;split <;> simp [List.filterMap_map,Function.comp_def,continuing]
private theorem other_none (x : ℕ) (ps : Word) (gs : List (List Entry)) :
    ((gs.flatMap (other x ps)).filterMap continuing)=[] := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons,List.filterMap_append,ih,List.append_nil];rfl

private theorem tied (F : ℕ → ℕ) (mon : Monotone F) (p : Word) (xs : List Entry) :
    let cs := sameDepth p xs
    (cs.filterMap continuing).length ≤ 1 ∧ childSize cs ≤ xs.length ∧
    work F cs ≤ 6*allowance F xs.length (childSize cs) := by
  cases p with
  | nil =>
    have h := allowance_pos F mon (show 0≤xs.length by omega)
    change 0 ≤ 1 ∧ 0 ≤ xs.length ∧ F (rank xs.length)+0 ≤ 6*allowance F xs.length 0
    exact ⟨by decide,Nat.zero_le _,by omega⟩
  | cons x ps =>
    let bs := bins (fun e => nextKey e.2) xs
    let h := splitAt bs (x+1)
    let gs := payloads bs h.lower ++ payloads bs h.upper
    let cs := gs.flatMap (other x ps) ++ (h.equal.toList.map (fun i => Call.same ps (transform tails (contentsOf bs i.1))))
    change (cs.filterMap continuing).length ≤ 1 ∧ childSize cs ≤ xs.length ∧ _
    have rest : cs.filterMap continuing=h.equal.toList.map (fun i => (ps,transform tails (contentsOf bs i.1))) := by
      simp only [cs,List.filterMap_append,other_none,List.nil_append]
      cases he : h.equal <;> rfl
    have single : (cs.filterMap continuing).length ≤ 1 := by rw [rest,List.length_map]; cases h.equal <;> simp
    have val : childSize cs= (h.equal.toList.map (fun i => (transform tails (contentsOf bs i.1)).length)).sum := by simp [childSize,rest,List.map_map,Function.comp_def]
    have cert : childSize cs=0 ∨ ∃ a∈h.equal.toList,childSize cs≤(contentsOf bs a.1).length := by
      cases he : h.equal with
      | none => left;simp [val,he]
      | some a => right;exact ⟨a,by simp [he],by simpa [val,he] using tailed (contentsOf bs a.1)⟩
    have pop : childSize cs ≤ xs.length := by
      rcases cert with z|⟨a,ha,le⟩
      · omega
      · exact le.trans (eq_size xs _ _ a ha)
    refine ⟨single,pop,?_⟩
    have cap := payload_bound xs (fun e => nextKey e.2) (x+1) (childSize cs) F mon cert
    have sum := bound_flat gs (other x ps) (charge F) F 3 (cost_other F mon x ps)
    change (gs.map (charge F)).sum ≤ _ at cap
    have first : work F cs=work F (gs.flatMap (other x ps)) := by
      dsimp only [cs];rw [wc];cases he : h.equal <;> simp [work,score]
    change work F cs ≤ _
    rw [first]
    change _ ≤ 6*allowance F xs.length (childSize cs)
    omega

private theorem early_flat (r p : Word) (gs : List (List Entry)) :
    gs.flatMap (fun x => [early r p x])=gs.map (early r p) := by induction gs <;> simp_all

private theorem edit_head (F : ℕ → ℕ) (mon : Monotone F) (r p : Word) (xs : List Entry) :
    let cs := batch r p xs
    (cs.filterMap continuing).length ≤ 1 ∧ childSize cs ≤ xs.length ∧
    work F cs ≤ 12*allowance F xs.length (childSize cs) := by
  let d := lcp r p
  let bs := bins (fun e => lcp r e.2) xs
  let h := splitAt bs d
  let gl := payloads bs h.lower
  let gu := payloads bs h.upper
  let lhs := gl.map (early r p) ++ gu.flatMap (late r p)
  let rest := h.equal.toList.flatMap (fun i => sameDepth (p.drop d) (suffixes i.1 (contentsOf bs i.1)))
  let cs := lhs ++ rest
  have nc : lhs.filterMap continuing=[] := by simp only [lhs,List.filterMap_append,early_none,late_none,List.nil_append]
  have con : cs.filterMap continuing=rest.filterMap continuing := by simp only [cs,List.filterMap_append,nc,List.nil_append]
  have same : childSize cs=childSize rest := by simp only [childSize,con]
  have lower := bound_flat gl (fun x => [early r p x]) (charge F) F 3 (cost_early F mon r p)
  rw [early_flat] at lower
  have upper := bound_flat gu (late r p) (charge F) F 3 (cost_late F mon r p)
  have both : work F lhs ≤ 3*((gl++gu).map (charge F)).sum := by simp only [lhs,wc,List.map_append,List.sum_append];omega
  have ext : (rest.filterMap continuing).length≤1 ∧ childSize rest≤xs.length ∧
      (childSize rest=0 ∨ ∃ a∈h.equal.toList,childSize rest ≤ (contentsOf bs a.1).length) ∧
      work F rest ≤ 6*allowance F xs.length (childSize rest) := by
    cases he : h.equal with
    | none => simp [rest,he,childSize,work]
    | some a =>
      let ys := suffixes a.1 (contentsOf bs a.1)
      have hr : rest=sameDepth (p.drop d) ys := by simp [rest,he,ys]
      have len : ys.length=(contentsOf bs a.1).length := List.length_map ..
      have ha : a∈h.equal.toList := by simp [he]
      have size := eq_size xs (fun e => lcp r e.2) d a ha
      have ⟨cnt,pop,bound⟩ := tied F mon (p.drop d) ys
      rw [hr]
      refine ⟨cnt,pop.trans (len ▸ size),Or.inr ⟨a,by simp,pop.trans len.le⟩,?_⟩
      exact bound.trans (Nat.mul_le_mul_left _ (more F (len ▸ size)))
  obtain ⟨count,pop,cert,tail⟩ := ext
  have cap := payload_bound xs (fun e => lcp r e.2) d (childSize rest) F mon cert
  change ((gl++gu).map (charge F)).sum ≤ _ at cap
  change (cs.filterMap continuing).length ≤ 1 ∧ childSize cs ≤ xs.length ∧ work F cs ≤ 12*allowance F xs.length (childSize cs)
  rw [con,same]
  dsimp only [cs];rw [wc]
  exact ⟨count,pop,by omega⟩

open DynApproxIdx.Main.SubstitutionErrata

private theorem changed_keys (r : Word) (db : List Entry) :
    (transform (corrected r) db).length ≤ (transform (copies r) db).length := by
  induction db with
  | nil => simp [transform]
  | cons e es ih =>
    have h : (corrected r e.2).length ≤ (copies r e.2).length := by
      unfold corrected copies;dsimp only
      cases r.drop (lcp r e.2) <;> cases e.2.drop (lcp r e.2) <;> simp
    simp only [transform,List.flatMap_cons,List.length_append,List.length_map] at *
    omega
private theorem append_compare (F : ℕ → ℕ) {α : Type} (ls : List α) (f g : α → List Call)
    (one : ∀ a,work F (f a) ≤ work F (g a) ∧ (f a).filterMap continuing = (g a).filterMap continuing) :
    work F (ls.flatMap f) ≤ work F (ls.flatMap g) ∧
    (ls.flatMap f).filterMap continuing = (ls.flatMap g).filterMap continuing := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.flatMap_cons,wc,List.filterMap_append]
    exact ⟨Nat.add_le_add (one a).1 ih.1,by rw [(one a).2,ih.2]⟩
private theorem singly {α : Type} (gs : List α) (f : α → Call) :
    gs.flatMap (fun x => [f x])=gs.map f := by induction gs <;> simp_all
private theorem ham_head (F : ℕ → ℕ) (mon : Monotone F) (r p : Word) (xs : List Entry) :
    work F (requests r p xs) ≤ work F (batch r p xs) ∧
    (requests r p xs).filterMap continuing = (batch r p xs).filterMap continuing := by
  let bs := bins (fun e => lcp r e.2) xs
  let d := lcp r p
  let h := splitAt bs d
  have earlyCmp := append_compare F (payloads bs h.lower)
    (fun z => [first r p z]) (fun z => [early r p z]) (by
      intro z; refine ⟨?_,rfl⟩
      simpa [first,early,work,score] using mon (show rank (transform (corrected r) z).length ≤ rank (transform (copies r) z).length from Nat.log_mono_right (changed_keys r z)))
  simp only [singly] at earlyCmp
  have lateCmp := append_compare F (payloads bs h.upper) (last r p) (late r p) (by
    intro z;unfold last late
    by_cases stop : lcp r p=p.length
    · simp [stop]
    · simp only [if_neg stop];unfold corrected patterns;dsimp only
      cases hh : r.drop (lcp r p) <;> cases jj : p.drop (lcp r p) <;> simp [work,score,continuing] <;> first | rfl | omega)
  have tiedCmp := append_compare F h.equal.toList
    (fun i => equalDepth (p.drop d) (suffixes i.1 (contentsOf bs i.1)))
    (fun i => sameDepth (p.drop d) (suffixes i.1 (contentsOf bs i.1))) (by
      intro i
      let ys := suffixes i.1 (contentsOf bs i.1)
      change work F (equalDepth _ ys) ≤ work F (sameDepth _ ys) ∧ _
      cases ep : p.drop d with
      | nil => exact ⟨le_rfl,rfl⟩
      | cons x ps =>
        let sy := bins (fun e => nextKey e.2) ys
        let hh := splitAt sy (x+1)
        let gs := payloads sy hh.lower ++ payloads sy hh.upper
        have c := append_compare F gs (fun z => [Call.less ps (transform tails z)]) (other x ps) (by
          intro z;refine ⟨?_,rfl⟩;simp [work,other,score];omega)
        rw [singly] at c
        simp only [equalDepth,sameDepth,wc,List.filterMap_append]
        exact ⟨Nat.add_le_add_right c.1 _,congrArg (fun a => a++_) c.2⟩)
  unfold requests batch
  simp only [wc,List.filterMap_append]
  exact ⟨Nat.add_le_add (Nat.add_le_add earlyCmp.1 lateCmp.1) tiedCmp.1,
    congrArg₂ List.append (congrArg₂ List.append earlyCmp.2 lateCmp.2) tiedCmp.2⟩

theorem solution (substitutions : Bool) (F : ℕ → ℕ) (mon : Monotone F) (r p : Word) (xs : List Entry) :
    let cs := requestsFor substitutions r p xs
    (cs.filterMap continuing).length ≤ 1 ∧ childSize cs ≤ xs.length ∧
    work F cs ≤ 12*allowance F xs.length (childSize cs) ∧
    cs.filterMap continuing = (batch r p xs).filterMap continuing := by
  obtain ⟨n,s,w⟩ := edit_head F mon r p xs
  cases substitutions with
  | false => exact ⟨n,s,w,rfl⟩
  | true =>
    have ⟨bound,eq⟩ := ham_head F mon r p xs
    change ((requests r p xs).filterMap _).length ≤ _ ∧ _ ∧ _ ∧ _
    have same : childSize (requests r p xs)=childSize (batch r p xs) := by simp only [childSize,eq]
    exact ⟨eq ▸ n,same ▸ s,same ▸ bound.trans w,eq⟩
