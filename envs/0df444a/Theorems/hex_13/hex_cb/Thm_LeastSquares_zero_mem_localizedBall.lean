-- Prove2me | Theorems.hex_13.hex_cb.Thm_LeastSquares_zero_mem_localizedBall
-- name    : LeastSquares.zero_mem_localizedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:33.112772+00:00
-- url     : https://prove2.me/theorems/13cb4914-85a1-542b-af2f-1dc518287ec6
-- title:
--   Least Squares: zero mem localized Ball
-- statement:
--   The zero function is in the localized ball for any positive radius
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L153-L160
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L153-L160

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.zero_mem_localizedBall {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin n → X} :
    (0 : X → ℝ) ∈ localizedBall H δ x := by sorry
