-- Prove2me | solution 2 for Airr_86VV0F.OV97.plucker_projection_domination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:43:52.982235+00:00
-- url     : https://prove2.me/submissions/9521443b-b361-4e45-b5f6-2d9f4794e145

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_e3.hex_aa.Thm_Airr_86VV0F_OV97_triangle_quadratic_nonneg

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (U V W x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hU : 2 * x ≤ U) (hV : 2 * y ≤ V) (hW : 2 * z ≤ W)
    (hxy : z ≤ x + y) (hxz : y ≤ x + z) (hyz : x ≤ y + z) :
    8 * (x * x + y * y + z * z) ≤
      4 * (x * x + y * y + z * z) + 2 * (U * V + U * W + V * W) := by
  have hUV : (2 * x) * (2 * y) ≤ U * V :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hU (by omega)) (Int.mul_le_mul_of_nonneg_left hV (by omega))
  have hUW : (2 * x) * (2 * z) ≤ U * W :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hU (by omega)) (Int.mul_le_mul_of_nonneg_left hW (by omega))
  have hVW : (2 * y) * (2 * z) ≤ V * W :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hV (by omega)) (Int.mul_le_mul_of_nonneg_left hW (by omega))
  have hmul_xy : (2 * x) * (2 * y) = 4 * (x * y) := by
    have : (2 : Int) * 2 = 4 := rfl
    rw [← this]; ac_rfl
  have hmul_xz : (2 * x) * (2 * z) = 4 * (x * z) := by
    have : (2 : Int) * 2 = 4 := rfl
    rw [← this]; ac_rfl
  have hmul_yz : (2 * y) * (2 * z) = 4 * (y * z) := by
    have : (2 : Int) * 2 = 4 := rfl
    rw [← this]; ac_rfl
  have htri := triangle_quadratic_nonneg x y z hx hy hz hxy hxz hyz
  omega
