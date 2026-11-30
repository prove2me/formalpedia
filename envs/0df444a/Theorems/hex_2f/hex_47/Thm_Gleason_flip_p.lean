-- Prove2me | Theorems.hex_2f.hex_47.Thm_Gleason_flip_p
-- name    : Gleason.flip_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:29:02.641627+00:00
-- url     : https://prove2.me/theorems/2f47f68b-4e27-59fa-91dd-cadd9533d6ff
-- title:
--   Gleason: flip p
-- statement:
--   The reflection in `p^⊥` preserves `h`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L439-L442
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L439-L442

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
omit hrotr

theorem Gleason.flip_p (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) : h (reflect p s) = h s := by sorry
