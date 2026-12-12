-- Prove2me | solution 2 for CovariantQECGeometry.minkowski_l2_strict_improvement_over_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:58:18.132076+00:00
-- url     : https://prove2.me/submissions/1db5e892-9788-45e1-b323-50daa7e39aad

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (K a b : Int) (hK : 2 ≤ K) (hab : a < b) (hb : 0 < b) :
    (K * a - (K - 1) * b) ^ 2 - (b ^ 2 - K ^ 2 * (b ^ 2 - a ^ 2))
      = 2 * K * (K - 1) * b * (b - a)
    ∧ 0 < 2 * K * (K - 1) * b * (b - a) := by
  constructor
  · grind
  · have h1 : 0 < K * (K - 1) := Int.mul_pos (by omega) (by omega)
    have h2 : 0 < b * (b - a) := Int.mul_pos hb (by omega)
    have h3 : 0 < (K * (K - 1)) * (b * (b - a)) := Int.mul_pos h1 h2
    grind
