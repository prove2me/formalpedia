-- Prove2me | Theorems.hex_46.hex_34.Thm_LeastSquares_empiricalNorm_smul_linear
-- name    : LeastSquares.empiricalNorm_smul_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:14.575987+00:00
-- url     : https://prove2.me/theorems/4634615f-f21d-5500-a1cf-93de1f537648
-- title:
--   Least Squares: empirical Norm smul linear
-- statement:
--   Scaling lemma: if θ achieves empirical norm r, then c•θ achieves empirical norm |c|*r.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L145-L160
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L145-L160

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empiricalNorm_smul_linear
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 ≤ c) :
    empiricalNorm n (fun i => c * @inner ℝ _ _ θ (x i)) =
    c * empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) := by sorry
