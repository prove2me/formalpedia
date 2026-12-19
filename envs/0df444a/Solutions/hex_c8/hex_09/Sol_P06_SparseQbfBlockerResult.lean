-- Prove2me | solution 1 for P06_SparseQbfBlockerResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:42:39.050679+00:00
-- url     : https://prove2.me/submissions/6c21c458-15fd-4d3d-8401-183a39e0cf73

import Definitions.hex_ba.hex_cc.Def_P06_SparseQbfBlockerModel
import Theorems.hex_65.hex_16.Thm_P06_EncodedQbfBlockerResult

open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG
namespace SparseBlocker
theorem bounded (c : CNF) (x : Nat) :
    ∀ d ∈ compact c x, ∀ l ∈ d, l.1 < W c := by
  intro d hd l hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  have h : p.1 ∈ labels c := List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨e, he, hp⟩, rfl⟩
  have := List.idxOf_lt_length_iff.mpr h
  change rename c x p.1 < W c
  unfold W rename
  split <;> omega

theorem relabel_eval (a b : Assignment) (r : Nat → Nat) (c : CNF)
    (h : ∀ i ∈ labels c, a i = b (r i)) :
    cnfSatisfied a c = cnfSatisfied b (relabel r c) := by
  have aux (d : List Literal) (hd : ∀ p ∈ d, a p.1 = b (r p.1)) :
      clauseSatisfied a d = clauseSatisfied b (d.map (fun l => (r l.1, l.2))) := by
    induction d with
    | nil => rfl
    | cons p ps ih =>
      have ht := ih (fun l hl => hd l (List.mem_cons_of_mem _ hl))
      simp only [List.map_cons, clauseSatisfied, literalSatisfied, ht, hd p (by simp)]
  induction c with
  | nil => rfl
  | cons d ds ih =>
    have hd := aux d (fun p hp => h p.1
      (List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨d, by simp, hp⟩, rfl⟩))
    have ht := ih (fun i hi => h i (by simp [labels] at hi ⊢; exact Or.inr hi))
    simp only [relabel, List.map_cons, cnfSatisfied, hd] at ht ⊢
    rw [ht]

def liftBits {n : Nat} (v : Fin n → Bool) (i : Nat) :=
  if h : i < n then v ⟨i,h⟩ else false

def back (c : CNF) (i : Nat) := (labels c)[i]?.getD 0

theorem back_idx (c : CNF) {i : Nat} (hi : i ∈ labels c) :
    back c ((labels c).idxOf i) = i := by
  have h := List.idxOf_lt_length_iff.mpr hi
  simp [back, List.getElem?_eq_getElem h, List.getElem_idxOf h]

theorem compression (c : CNF) (w x : Nat) (hxw : x ≤ w)
    (hv : ∀ i ∈ labels c, i < w) :
    Q c w x hxw ↔ Q (compact c x) (W c) (X c) (Nat.le_add_right _ _) := by
  have hX (i : Nat) (hi : i ∈ labels c) : (labels c).idxOf i < X c :=
    Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr hi)
  have hW (i : Nat) (hi : i ∈ labels c) : X c + (labels c).idxOf i < W c :=
    Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr hi) _
  constructor
  · rintro ⟨e,he⟩
    refine ⟨fun j => liftBits e (back c j.val), ?_⟩
    intro u
    let oldU : Fin (w-x) → Bool := fun j => liftBits u ((labels c).idxOf (x+j.val))
    rw [← he oldU]
    symm
    apply relabel_eval
    intro i hi
    have hw := hv i hi
    have hw' := hW i hi
    have hx' := hX i hi
    have hu : (labels c).idxOf i < W c - X c := by omega
    by_cases h : i < x
    · simp [rename, mergeFiniteAssignments, h, hx', liftBits, back_idx c hi]
    · have hn : ¬ X c + (labels c).idxOf i < X c := by omega
      simp [rename, mergeFiniteAssignments, h, hw, hw', hn, oldU, liftBits,
        Nat.add_sub_of_le (Nat.le_of_not_gt h), hu]
  · rintro ⟨e,he⟩
    refine ⟨fun j => liftBits e ((labels c).idxOf j.val), ?_⟩
    intro u
    let newU : Fin (W c-X c) → Bool := fun j => liftBits u (back c j.val - x)
    rw [← he newU]
    apply relabel_eval
    intro i hi
    have hw := hv i hi
    have hw' := hW i hi
    have hx' := hX i hi
    by_cases h : i < x
    · simp [rename, mergeFiniteAssignments, h, hx', liftBits]
    · have hn : ¬ X c + (labels c).idxOf i < X c := by omega
      have hu : i-x < w-x := by omega
      simp [rename, mergeFiniteAssignments, h, hw, hw', hn, newU, liftBits,
        back_idx c hi, hu]

theorem firstSlot (c : CNF) (x i : Nat) (hi : i ∈ labels c) :
    (labels c)[(labels c).idxOf i]? = some i ∧ (rename c x i < X c ↔ i < x) := by
  have h := List.idxOf_lt_length_iff.mpr hi
  constructor
  · rw [List.getElem?_eq_getElem h, List.getElem_idxOf h]
  · unfold rename X
    split <;> omega

theorem injectiveOnLabels (c : CNF) (x i : Nat) (hi : i ∈ labels c)
    (j : Nat) (hj : j ∈ labels c) (he : rename c x i = rename c x j) : i = j := by
  have same : i < x ↔ j < x := by
    rw [← (firstSlot c x i hi).2, ← (firstSlot c x j hj).2, he]
  have idx : (labels c).idxOf i = (labels c).idxOf j := by
    unfold rename at he
    split at he <;> split at he <;> omega
  exact (back_idx c hi).symm.trans ((congrArg (back c) idx).trans (back_idx c hj))

end SparseBlocker

open SparseBlocker

theorem solution (c : CNF) (w x : Nat) (hxw : x ≤ w)
    (hv : ∀ i ∈ labels c, i < w) : SparseBlocker.Statement c w x hxw := by
  have hq := compression c w x hxw hv
  have hw : 0 < W c := by unfold W X; omega
  have hx : 0 < X c := Nat.succ_pos _
  have ht := (_root_.P06_EncodedQbfBlockerResult (compact c x) (W c) (X c)
    hw hx (Nat.le_add_right _ _) (bounded c x)).1
  refine ⟨?_, ?_, firstSlot c x, injectiveOnLabels c x, bounded c x, hq, ht.trans hq.symm⟩
  · simp only [W, X, labels, List.length_map]
    omega
  · simp only [X, labels, List.length_map]

#print axioms _root_.solution
