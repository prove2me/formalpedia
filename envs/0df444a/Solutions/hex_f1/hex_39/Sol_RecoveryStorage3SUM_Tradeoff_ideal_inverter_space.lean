-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.ideal_inverter_space
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:37.204697+00:00
-- url     : https://prove2.me/submissions/0c5e5b82-c8ca-4eaf-8a34-543f36482e45

import Mathlib
set_option autoImplicit false
theorem solution (n ε Lp : ℝ) (hn : 1 < n) (hLp : Lp ≤ 12 * n ^ (2 : ℝ) * Real.log n ^ 5) :
    2 * Lp / n ^ (2 * ε) ≤ 24 * n ^ (2 - 2 * ε) * Real.log n ^ 5 := by
  have hn0 : 0 < n := by linarith
  have hT : 0 < n ^ (2 * ε) := Real.rpow_pos_of_pos hn0 _
  have hsub : n ^ (2 - 2 * ε) = n ^ (2 : ℝ) / n ^ (2 * ε) := Real.rpow_sub hn0 _ _
  rw [hsub, div_le_iff₀ hT]
  have : 24 * (n ^ (2 : ℝ) / n ^ (2 * ε)) * Real.log n ^ 5 * n ^ (2 * ε) =
      24 * n ^ (2 : ℝ) * Real.log n ^ 5 := by
    field_simp
  rw [this]
  linarith
