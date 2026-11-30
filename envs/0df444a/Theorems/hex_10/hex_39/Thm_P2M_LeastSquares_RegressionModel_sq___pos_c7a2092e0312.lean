-- Prove2me | Theorems.hex_10.hex_39.Thm_P2M_LeastSquares_RegressionModel_sq___pos_c7a2092e0312
-- name    : P2M_LeastSquares_RegressionModel_sq___pos_c7a2092e0312
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:07:40.348875+00:00
-- url     : https://prove2.me/theorems/103901d4-36b3-5e07-9fd1-c508bc4419b3
-- title:
--   P2 M Least Squares Regression Model sq   pos c7a2092e0312: P2 M Least Squares Regression Model sq   pos c7a2092e0312
-- statement:
--   σ² is positive
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L277-L278
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L277-L278

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
variable {n : ℕ}

theorem P2M_LeastSquares_RegressionModel_sq___pos_c7a2092e0312 (M : RegressionModel n X) : 0 < M.σ ^ 2 := by sorry

alias «LeastSquares».«RegressionModel».«sq_σ_pos» := P2M_LeastSquares_RegressionModel_sq___pos_c7a2092e0312
