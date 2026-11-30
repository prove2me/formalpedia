-- Prove2me | Theorems.hex_1f.hex_10.Thm_LeastSquares_process_at_zero
-- name    : LeastSquares.process_at_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:06.184665+00:00
-- url     : https://prove2.me/theorems/1f102683-196a-5db9-b346-6a554067439a
-- title:
--   Least Squares: process at zero
-- statement:
--   The empirical process at zero is zero
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L175-L177
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L175-L177

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.process_at_zero {w : Fin n → ℝ} {x : Fin n → X} :
    (n : ℝ)⁻¹ * ∑ i, w i * (0 : X → ℝ) (x i) = 0 := by sorry
