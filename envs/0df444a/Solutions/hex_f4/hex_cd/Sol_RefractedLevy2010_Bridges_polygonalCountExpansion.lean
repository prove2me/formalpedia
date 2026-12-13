-- Prove2me | solution 1 for RefractedLevy2010.Bridges.polygonalCountExpansion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:38:28.307123+00:00
-- url     : https://prove2.me/submissions/698d8267-dc39-4a46-ac8e-1a606979578e

import Mathlib

open Set Finset
open scoped BigOperators
noncomputable section

theorem solution (N : ℝ → ℝ) (h0 : N 0=0) (n : ℕ) (u : ℝ)
    (hu : 0 ≤ u) (hun : u ≤ n) :
    let k := ⌊u⌋₊
    let v := u-(k:ℝ)
    (∑ j ∈ Finset.range n,
      (N ((j:ℝ)+1)-N j-1)*max 0 (min 1 (u-j))) =
    (1-v)*(N k-k)+v*(N ((k:ℝ)+1)-((k:ℝ)+1)) := by
  intro k v
  have hk : k ≤ n := by
    exact_mod_cast (show (k:ℝ) ≤ (n:ℝ) from (Nat.floor_le hu).trans hun)
  have hku : (k:ℝ) ≤ u := Nat.floor_le hu
  have huk : u < (k:ℝ)+1 := Nat.lt_floor_add_one _
  let F (j : ℕ) := (N ((j:ℝ)+1)-N j-1)*max 0 (min 1 (u-j))
  have hAfter (j : ℕ) (hj : k < j) : F j=0 := by
    have hcast : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hj
    have HH : u-(j:ℝ) ≤ 0 := sub_nonpos.mpr (huk.le.trans hcast)
    dsimp [F]
    rw [min_eq_right (HH.trans zero_le_one),max_eq_left HH,mul_zero]
  have hEq : (∑ j ∈ range n,F j) = ∑ j ∈ range (k+1),F j := by
    rcases lt_or_eq_of_le hk with h|h
    · symm
      apply Finset.sum_subset (range_subset_range.mpr (Nat.succ_le_of_lt h))
      intro j hj hn
      exact hAfter j (by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hn)
    · rw [h,Finset.sum_range_succ]
      have h' : F n=0 := by
        have heu : u=(n:ℝ) := le_antisymm hun (h ▸ hku)
        simp [F,heu]
      rw [h',add_zero]
  change (∑ j ∈ range n,F j) = _
  rw [hEq,Finset.sum_range_succ]
  have hBefore : (∑ j ∈ range k,F j) = ∑ j ∈ range k,(N ((j:ℝ)+1)-N j-1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hcast : (j:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have H : 1 ≤ u-j := by linarith
    simp [F,min_eq_left H]
  have ht (k : ℕ) : (∑ j ∈ range k,(N ((j:ℝ)+1)-N j-1)) = N k-k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      ring
  rw [hBefore,ht]
  have hv0 : 0 ≤ v := sub_nonneg.mpr hku
  have hv1 : v ≤ 1 := by dsimp [v]; linarith
  change (N k-(k:ℝ))+(N ((k:ℝ)+1)-N k-1)*max 0 (min 1 v) = _
  rw [min_eq_right hv1,max_eq_right hv0]
  ring
