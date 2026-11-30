-- Prove2me | Theorems.hex_1a.hex_3e.Thm_Gleason_quadFrame_add_rot_r
-- name    : Gleason.quadFrame_add_rot_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:25:03.630269+00:00
-- url     : https://prove2.me/theorems/1a3ea61b-64a1-4dad-9473-efa44b6bdf4f
-- title:
--   Gleason: quad Frame add rot r
-- statement:
--   The pole identity for the quadratic form at `r`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L285-L291
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L285-L291

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F

theorem Gleason.quadFrame_add_rot_r (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) :
    quadFrame M α m p q r s + quadFrame M α m p q r (rot r s)
      = (M + α) - ((M + α) - 2 * m) * latitude r s := by sorry
