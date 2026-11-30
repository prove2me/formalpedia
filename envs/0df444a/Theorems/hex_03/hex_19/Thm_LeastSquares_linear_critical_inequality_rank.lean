-- Prove2me | Theorems.hex_03.hex_19.Thm_LeastSquares_linear_critical_inequality_rank
-- name    : LeastSquares.linear_critical_inequality_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:43.058263+00:00
-- url     : https://prove2.me/theorems/0319828a-15f9-535f-9ae6-5368d57a77cd
-- title:
--   Least Squares: linear critical inequality rank
-- statement:
--   The critical inequality using rank is satisfied at δ_star for linear predictors.
--
--   This generalizes `linear_critical_inequality` by using the Gaussian complexity bound
--   with rank instead of dimension d.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L476-L519
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L476-L519

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_critical_inequality_rank (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (hσ : 0 < σ)
    (hr : 0 < designMatrixRank x)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    satisfiesCriticalInequality n σ (linear_δ_star_rank σ (designMatrixRank x) n)
      (shiftedClass (linearPredictorClass d) f_star) x := by sorry
