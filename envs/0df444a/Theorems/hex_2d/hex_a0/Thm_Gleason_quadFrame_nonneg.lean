-- Prove2me | Theorems.hex_2d.hex_a0.Thm_Gleason_quadFrame_nonneg
-- name    : Gleason.quadFrame_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:25:27.95239+00:00
-- url     : https://prove2.me/theorems/2da0b19c-b681-4ad0-88ce-46244bb79b31
-- title:
--   Gleason: quad Frame nonneg
-- statement:
--   The Gleason construction uses the quad Frame nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L294-L296
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L294-L296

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
omit F

theorem Gleason.quadFrame_nonneg (hM : 0 ≤ M) (hα : 0 ≤ α) (hm : 0 ≤ m) (s : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ quadFrame M α m p q r s := by sorry
