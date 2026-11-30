-- Prove2me | Theorems.hex_26.hex_37.Thm_LeastSquares_linear_minimax_rate_rank
-- name    : LeastSquares.linear_minimax_rate_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:10.185439+00:00
-- url     : https://prove2.me/theorems/26372221-680e-5890-8df1-816eeb74f2de
-- title:
--   Least Squares: linear minimax rate rank
-- statement:
--   Main theorem with rank: Linear regression achieves the rate O(σ²r/n).
--
--   This generalizes `linear_minimax_rate` by replacing the full-rank assumption
--   `hinj` with the weaker assumption `0 < designMatrixRank M.x`.
--
--   There exist constants C₁, C₂ > 0 such that with probability at least 1 - exp(-C₂·r),
--   the squared L²-error satisfies:
--     ‖f̂ - f*‖²_n ≤ C₁ · σ² · r / n
--
--   where r = designMatrixRank x is the rank of the design matrix.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L594-L676
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L594-L676

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_minimax_rate_rank (hn : 0 < n)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hr : 0 < designMatrixRank M.x)
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    ∃ C₁ C₂ : ℝ, C₁ > 0 ∧ C₂ > 0 ∧
      (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          C₁ * M.σ^2 * (designMatrixRank M.x) / n}).toReal ≥
        1 - exp (-C₂ * (designMatrixRank M.x)) := by sorry
