-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.pairs_le_p
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:18:15.135068+00:00
-- url     : https://prove2.me/submissions/bee1c570-4d25-461b-b337-c7cc8a1da165

import Mathlib
set_option autoImplicit false
theorem solution (n δ p : ℝ) (hn : 0 < n) (hlog : 1 ≤ Real.log n)
    (hp : n ^ (2 - δ) * Real.log n ^ 3 ≤ p) :
    n ^ (2 : ℝ) / (6 * n ^ δ * Real.log n ^ 2) ≤ p := by
  have hl : 0 < Real.log n := by linarith
  have hnd : 0 < n ^ δ := Real.rpow_pos_of_pos hn δ
  have hn2 : 0 < n ^ (2 - δ) := Real.rpow_pos_of_pos hn _
  have hsplit : n ^ (2 : ℝ) = n ^ δ * n ^ (2 - δ) := by
    rw [← Real.rpow_add hn]; norm_num
  rw [div_le_iff₀ (by positivity), hsplit]
  have hl5 : 1 ≤ Real.log n ^ 5 := one_le_pow₀ hlog
  have h1 : n ^ (2 - δ) ≤ n ^ (2 - δ) * Real.log n ^ 3 * (6 * Real.log n ^ 2) := by
    have : n ^ (2 - δ) * Real.log n ^ 3 * (6 * Real.log n ^ 2) = n ^ (2 - δ) * (6 * Real.log n ^ 5) := by ring
    rw [this]
    nlinarith
  calc n ^ δ * n ^ (2 - δ) ≤ n ^ δ * (n ^ (2 - δ) * Real.log n ^ 3 * (6 * Real.log n ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hnd.le
    _ ≤ n ^ δ * (p * (6 * Real.log n ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hnd.le
        exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ = p * (6 * n ^ δ * Real.log n ^ 2) := by ring
