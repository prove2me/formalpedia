-- Prove2me | Theorems.hex_1b.hex_38.Thm_Gleason_quadFrame_eq_dotProduct
-- name    : Gleason.quadFrame_eq_dotProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:26:22.998642+00:00
-- url     : https://prove2.me/theorems/1b3800f7-00d4-42f1-897d-9b9279b7d9d3
-- title:
--   Gleason: quad Frame eq dot Product
-- statement:
--   The quadratic form as a matrix: `s ⬝ A s` with `A = M p pᵀ + α q qᵀ + m r rᵀ`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L311-L316
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L311-L316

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

theorem Gleason.quadFrame_eq_dotProduct (s : EuclideanSpace ℝ (Fin 3)) :
    quadFrame M α m p q r s = ⇑s ⬝ᵥ ((M • vecMulVec (⇑p) (⇑p) + α • vecMulVec (⇑q) (⇑q)
      + m • vecMulVec (⇑r) (⇑r)) *ᵥ ⇑s) := by sorry
