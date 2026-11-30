-- Prove2me | Theorems.hex_07.hex_af.Thm_P2M_LeastSquares_linear___star_eq_790814b8232d
-- name    : P2M_LeastSquares_linear___star_eq_790814b8232d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:40.63318+00:00
-- url     : https://prove2.me/theorems/07af640c-bbe4-5b66-9c60-a14a4636553b
-- title:
--   P2 M Least Squares linear   star eq 790814b8232d: P2 M Least Squares linear   star eq 790814b8232d
-- statement:
--   The P2 M Least Squares linear   star eq 790814b8232d construction uses the P2 M Least Squares linear   star eq 790814b8232d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L65-L68
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L65-L68

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem P2M_LeastSquares_linear___star_eq_790814b8232d (σ : ℝ) (d n : ℕ) :
    linear_δ_star σ d n = 192 * Real.sqrt 2 * σ * Real.sqrt d / Real.sqrt n := by sorry

alias «LeastSquares».«linear_δ_star_eq» := P2M_LeastSquares_linear___star_eq_790814b8232d
