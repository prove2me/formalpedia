-- Prove2me | solution 1 for QuantumMolecularMotors.T24_universal_ps_restoration_at_A6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:14:18.631308+00:00
-- url     : https://prove2.me/submissions/85d2410a-6658-4299-9c6c-02f71a0a80a5

import Mathlib

theorem solution (A d : Int) (hA : 6 ≤ A) :
    (A * A) * (6 - A) ≤ (d * d) * (6 + A) := by
  nlinarith [mul_nonneg (mul_self_nonneg d) (by omega : (0:Int) ≤ 6+A), mul_nonneg (mul_self_nonneg A) (by omega : (0:Int) ≤ A-6)]
