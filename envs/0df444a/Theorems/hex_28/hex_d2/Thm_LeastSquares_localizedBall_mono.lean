-- Prove2me | Theorems.hex_28.hex_d2.Thm_LeastSquares_localizedBall_mono
-- name    : LeastSquares.localizedBall_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:06.296372+00:00
-- url     : https://prove2.me/theorems/28d2ef0b-c65b-5af4-b041-291f0e17c75f
-- title:
--   Least Squares: localized Ball mono
-- statement:
--   Localized balls are monotone in radius: B_n(δ; H) ⊆ B_n(t; H) when δ ≤ t
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L169-L172
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L169-L172

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.localizedBall_mono {H : Set (X → ℝ)} {δ t : ℝ} (hδt : δ ≤ t) {x : Fin n → X} :
    localizedBall H δ x ⊆ localizedBall H t x := by sorry
