-- Prove2me | Theorems.hex_41.hex_47.Thm_Gleason_rot_rot_p
-- name    : Gleason.rot_rot_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:29:21.371861+00:00
-- url     : https://prove2.me/theorems/4147f4a1-18ef-40ec-8663-88ca337c3650
-- title:
--   Gleason: rot rot p
-- statement:
--   The half-turn about `p`: `rot p (rot p s) = 2⟪p,s⟫ p − s`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L424-L428
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L424-L428

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  (heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s)
  (hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s)
  (hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s)
include F heven hrotp hrotr
omit heven hrotp hrotr

theorem Gleason.rot_rot_p (s : EuclideanSpace ℝ (Fin 3)) :
    rot p (rot p s) = (2 * ⟪p, s⟫_ℝ) • p - s := by sorry
