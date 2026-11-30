-- Prove2me | Theorems.hex_11.hex_74.Thm_LeastSquares_mem_l1BallImage_iff
-- name    : LeastSquares.mem_l1BallImage_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:19:06.548379+00:00
-- url     : https://prove2.me/theorems/117418b1-47b6-5746-8a99-1928d479ef6f
-- title:
--   Least Squares: mem l1 Ball Image iff
-- statement:
--   Membership characterization for l1BallImage
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L100-L104
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L100-L104

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.mem_l1BallImage_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {v : EmpiricalSpace n} :
    v ∈ l1BallImage x R ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
      v = fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i) := by sorry
