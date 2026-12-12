-- Prove2me | solution 1 for Airr_86VV0F.OV97.triangle_quadratic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:51:22.560248+00:00
-- url     : https://prove2.me/submissions/409869cc-e60e-4e47-9872-6112ccd97963

import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : z ≤ x + y) (hxz : y ≤ x + z) (hyz : x ≤ y + z) :
    0 ≤ 2 * (x * y) + 2 * (x * z) + 2 * (y * z) - x * x - y * y - z * z := by
  calc
    0 ≤ x * (y + z - x) + y * (x + z - y) + z * (x + y - z) :=
      Int.add_nonneg
        (Int.add_nonneg (Int.mul_nonneg hx (Int.sub_nonneg.mpr hyz))
          (Int.mul_nonneg hy (Int.sub_nonneg.mpr hxz)))
        (Int.mul_nonneg hz (Int.sub_nonneg.mpr hxy))
    _ = _ := by ring
