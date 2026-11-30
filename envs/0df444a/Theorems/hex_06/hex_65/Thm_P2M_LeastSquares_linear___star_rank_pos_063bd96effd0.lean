-- Prove2me | Theorems.hex_06.hex_65.Thm_P2M_LeastSquares_linear___star_rank_pos_063bd96effd0
-- name    : P2M_LeastSquares_linear___star_rank_pos_063bd96effd0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:24.223883+00:00
-- url     : https://prove2.me/theorems/066527d9-6e14-53b7-a70a-edbde7aba648
-- title:
--   P2 M Least Squares linear   star rank pos 063bd96effd0: P2 M Least Squares linear   star rank pos 063bd96effd0
-- statement:
--   The critical radius using rank is positive when σ > 0, r > 0, n > 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L467-L470
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L467-L470

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem P2M_LeastSquares_linear___star_rank_pos_063bd96effd0 {σ : ℝ} (hσ : 0 < σ) {r : ℕ} (hr : 0 < r) (hn : 0 < n) :
    0 < linear_δ_star_rank σ r n := by sorry

alias «LeastSquares».«linear_δ_star_rank_pos» := P2M_LeastSquares_linear___star_rank_pos_063bd96effd0
