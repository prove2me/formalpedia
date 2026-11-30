-- Prove2me | Theorems.hex_3d.hex_35.Thm_LeastSquares_criticalRadius_pos_of_exists
-- name    : LeastSquares.criticalRadius_pos_of_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:42.800748+00:00
-- url     : https://prove2.me/theorems/3d3583d6-4c16-5284-88f5-2219bbadda9b
-- title:
--   Least Squares: critical Radius pos of exists
-- statement:
--   The Least Squares construction uses the critical Radius pos of exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L81-L84
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L81-L84

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.criticalRadius_pos_of_exists {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    (h : CriticalRadiusExists n σ H x) :
    0 < criticalRadius n σ H x := by sorry
