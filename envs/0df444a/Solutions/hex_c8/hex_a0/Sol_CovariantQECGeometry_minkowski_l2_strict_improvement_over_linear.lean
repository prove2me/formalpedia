-- Prove2me | solution 1 for CovariantQECGeometry.minkowski_l2_strict_improvement_over_linear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:56:17.075009+00:00
-- url     : https://prove2.me/submissions/13457e32-e471-41be-9185-86c9ebd8916f

import Mathlib
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
open CovariantQECGeometry

theorem solution (K a b : Int) (hK : 2 ≤ K) (hab : a < b) (hb : 0 < b) :
    (K * a - (K - 1) * b) ^ 2 - (b ^ 2 - K ^ 2 * (b ^ 2 - a ^ 2))
      = 2 * K * (K - 1) * b * (b - a)
    ∧ 0 < 2 * K * (K - 1) * b * (b - a) := by
  refine ⟨by ring, ?_⟩
  have h1 : 0 < K - 1 := by linarith
  have h2 : 0 < b - a := by linarith
  have h3 : 0 < K := by linarith
  positivity
