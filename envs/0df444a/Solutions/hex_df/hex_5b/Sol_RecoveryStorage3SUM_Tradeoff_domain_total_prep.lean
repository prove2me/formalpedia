-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.domain_total_prep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:17:14.467268+00:00
-- url     : https://prove2.me/submissions/93a3a8f2-9936-44f8-a0bb-94d0b27731ed

import Mathlib
set_option autoImplicit false
theorem solution (n J K Lp cJ cK : ℝ) (hn : 1 < n) (hJ0 : 0 ≤ J) (hK0 : 0 ≤ K) (hLp0 : 0 ≤ Lp)
    (hJ : J ≤ cJ * Real.log n) (hK : K ≤ cK * Real.log n)
    (hLp : Lp ≤ 12 * n ^ (2 : ℝ) * Real.log n ^ 5) :
    J * K * (2 * Lp) ≤ 24 * cJ * cK * n ^ (2 : ℝ) * Real.log n ^ 7 := by
  have hlog : 0 < Real.log n := Real.log_pos hn
  have hn2 : 0 ≤ n ^ (2 : ℝ) := by positivity
  have hcJ : 0 ≤ cJ * Real.log n := hJ0.trans hJ
  have hJK : J * K ≤ (cJ * Real.log n) * (cK * Real.log n) := mul_le_mul hJ hK hK0 hcJ
  calc J * K * (2 * Lp) ≤ (cJ * Real.log n) * (cK * Real.log n) * (2 * (12 * n ^ (2 : ℝ) * Real.log n ^ 5)) := by
        apply mul_le_mul hJK (by linarith) (by linarith) (by nlinarith [hK0.trans hK])
    _ = 24 * cJ * cK * n ^ (2 : ℝ) * Real.log n ^ 7 := by ring
