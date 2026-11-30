-- Prove2me | Theorems.hex_26.hex_29.Thm_Gleason_flip_r
-- name    : Gleason.flip_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:07:52.457809+00:00
-- url     : https://prove2.me/theorems/26294938-773d-56c1-88ea-745c15eb26fa
-- title:
--   Gleason: flip r
-- statement:
--   The reflection in `r^⊥` preserves `h`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L446-L449
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L446-L449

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
omit hrotp

theorem Gleason.flip_r (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) : h (reflect r s) = h s := by sorry
