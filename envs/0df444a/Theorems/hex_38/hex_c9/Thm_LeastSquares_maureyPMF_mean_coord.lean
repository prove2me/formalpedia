-- Prove2me | Theorems.hex_38.hex_c9.Thm_LeastSquares_maureyPMF_mean_coord
-- name    : LeastSquares.maureyPMF_mean_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:50.73564+00:00
-- url     : https://prove2.me/theorems/38c9b5f5-32ba-5d9b-b43e-1baaba08900b
-- title:
--   Least Squares: maurey PMF mean coord
-- statement:
--   Mean of maureyVec at coordinate i equals target_i = (1/√n) * ⟨θ, x_i⟩.
--   This is the unbiasedness property of Maurey's random variable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L262-L318
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L262-L318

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

theorem LeastSquares.maureyPMF_mean_coord (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hθ : l1norm θ ≤ R) (i : Fin n) :
    ∫ o, maureyVec x R o i ∂(maureyPMF θ R hθ).toMeasure = (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i) := by sorry
