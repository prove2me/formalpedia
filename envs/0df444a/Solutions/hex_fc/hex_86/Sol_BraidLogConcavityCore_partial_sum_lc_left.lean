-- Prove2me | solution 1 for BraidLogConcavityCore.partial_sum_lc_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:09:52.2554+00:00
-- url     : https://prove2.me/submissions/ac0e8bf9-b406-48cf-9197-5297ea1f87d2

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN
import Theorems.hex_24.hex_77.Thm_BraidLogConcavityCore_sumRange_mul_left
import Theorems.hex_7f.hex_c3.Thm_BraidLogConcavityCore_sumRange_nonneg
import Theorems.hex_5d.hex_65.Thm_BraidLogConcavityCore_sumRange_sub

open BraidLogConcavityCore

theorem solution (g : Nat → Int) (k : Nat)
    (hg0 : 0 ≤ g 0) (hgk : 0 ≤ g k)
    (hlc : ∀ j, j < k → g (k + 1) * g j ≤ g k * g (j + 1)) :
    sumRange g k * (sumRange g (k + 1) + g (k + 1)) ≤ (sumRange g (k + 1)) ^ 2 := by
  have hS : sumRange g (k + 1) = sumRange g k + g k := rfl
  have hsq : (sumRange g (k + 1)) ^ 2 = sumRange g (k + 1) * sumRange g (k + 1) := by
    simp [Int.pow_succ]
  rw [hsq]
  -- Reduce to `g(k+1) * sumRange g k <= g k * sumRange g (k+1)`
  suffices hkey : g (k + 1) * sumRange g k ≤ g k * sumRange g (k + 1) by
    rw [hS] at hkey ⊢
    simp only [Int.mul_add, Int.add_mul] at hkey ⊢
    have hc1 : g k * sumRange g k = sumRange g k * g k := Int.mul_comm _ _
    have hc2 : g (k + 1) * sumRange g k = sumRange g k * g (k + 1) := Int.mul_comm _ _
    omega
  -- Prove `g(k+1) * sumRange g k <= g k * (g 0 + sumRange (fun j => g (j+1)) k)`
  have hshift : ∀ m : Nat, sumRange g (m + 1) = g 0 + sumRange (fun j => g (j + 1)) m := by
    intro m
    induction m with
    | zero => simp [sumRange]
    | succ m ih =>
      unfold sumRange
      rw [ih]
      omega
  rw [hshift k, Int.mul_add, ← sumRange_mul_left (g (k + 1)), ← sumRange_mul_left (g k)]
  have h0 : 0 ≤ g k * g 0 := Int.mul_nonneg hgk hg0
  have hdiff : 0 ≤ sumRange (fun j => g k * g (j + 1) - g (k + 1) * g j) k := by
    apply sumRange_nonneg
    intro j hj
    have h := hlc j hj
    omega
  rw [sumRange_sub] at hdiff
  omega
