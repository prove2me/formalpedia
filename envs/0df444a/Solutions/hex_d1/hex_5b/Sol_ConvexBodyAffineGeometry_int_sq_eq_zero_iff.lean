-- Prove2me | solution 1 for ConvexBodyAffineGeometry.int_sq_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:50:11.456785+00:00
-- url     : https://prove2.me/submissions/1751b3ec-0eda-475b-839f-a75d62792fe7

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution (x : Int) : x ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · by_cases hp : 0 < x
      · have hpos : 0 < x * x := Int.mul_pos hp hp
        have hsq : x ^ 2 = x * x := by grind
        omega
      · have hneg : 0 < -x := by omega
        have hpos : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
        have hsq : x ^ 2 = (-x) * (-x) := by grind
        omega
  · intro h; rw [h]; rfl
