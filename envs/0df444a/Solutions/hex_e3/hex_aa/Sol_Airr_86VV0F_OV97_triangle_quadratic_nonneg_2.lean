-- Prove2me | solution 2 for Airr_86VV0F.OV97.triangle_quadratic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:43:36.47983+00:00
-- url     : https://prove2.me/submissions/ad6ba660-89a3-4066-a091-a34c17036f51

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : z ≤ x + y) (hxz : y ≤ x + z) (hyz : x ≤ y + z) :
    0 ≤ 2 * (x * y) + 2 * (x * z) + 2 * (y * z) - x * x - y * y - z * z := by
  have hid : 2 * (x * y) + 2 * (x * z) + 2 * (y * z) - x * x - y * y - z * z =
      x * (y + z - x) + y * (x + z - y) + z * (x + y - z) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add,
        Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm z y]; omega
  rw [hid]
  exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg hx (by omega)) (Int.mul_nonneg hy (by omega)))
                       (Int.mul_nonneg hz (by omega))
