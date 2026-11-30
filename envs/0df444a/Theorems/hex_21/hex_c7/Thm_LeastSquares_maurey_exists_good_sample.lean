-- Prove2me | Theorems.hex_21.hex_c7.Thm_LeastSquares_maurey_exists_good_sample
-- name    : LeastSquares.maurey_exists_good_sample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:59.852597+00:00
-- url     : https://prove2.me/theorems/21c73c63-e834-597e-93c1-7195e87c556a
-- title:
--   Least Squares: maurey exists good sample
-- statement:
--   Key Maurey bound: For k samples from the Maurey PMF, the expected distSq is bounded.
--   Specifically, there exists a sample f with distSq(maureyAvg f, target) ≤ R * l1norm θ / k.
--   This is because E[distSq] ≤ R * l1norm θ / k, and min ≤ E by pigeonhole.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L427-L823
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L427-L823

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

theorem LeastSquares.maurey_exists_good_sample (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hθ : l1norm θ ≤ R)
    (hcol : columnNormBound x) (hn : 0 < n) (k : ℕ) (hk : 0 < k) :
    ∃ f : Fin k → Option (Fin d × Bool),
      dist (maureyAvg x R k f) (fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)) ^ 2 ≤
        R * l1norm θ / k := by sorry
