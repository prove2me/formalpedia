-- Prove2me | solution 1 for Airr_86VV0F.OV97.plucker_projection_domination
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:02:23.537468+00:00
-- url     : https://prove2.me/submissions/e4165aea-115b-4006-b368-ffe606a0bb8d

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (U V W x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hU : 2 * x ≤ U) (hV : 2 * y ≤ V) (hW : 2 * z ≤ W)
    (hxy : z ≤ x + y) (hxz : y ≤ x + z) (hyz : x ≤ y + z) :
    8 * (x * x + y * y + z * z) ≤
      4 * (x * x + y * y + z * z) + 2 * (U * V + U * W + V * W) := by
  have tx := Int.mul_nonneg hx (Int.sub_nonneg.mpr hyz)
  have ty := Int.mul_nonneg hy (Int.sub_nonneg.mpr hxz)
  have tz := Int.mul_nonneg hz (Int.sub_nonneg.mpr hxy)
  have uv := Int.mul_le_mul hU hV (by omega) (by omega)
  have uw := Int.mul_le_mul hU hW (by omega) (by omega)
  have vw := Int.mul_le_mul hV hW (by omega) (by omega)
  grind
