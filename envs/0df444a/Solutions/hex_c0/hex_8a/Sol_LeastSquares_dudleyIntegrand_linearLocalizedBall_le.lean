-- Prove2me | solution 1 for LeastSquares.dudleyIntegrand_linearLocalizedBall_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:38:07.423721+00:00
-- url     : https://prove2.me/submissions/db6e30d3-6a12-4ef6-a781-883dae054d61

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Theorems.hex_76.hex_de.Thm_LeastSquares_sqrtEntropy_linearLocalizedBall_le

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
    ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
  unfold dudleyIntegrand
  apply ENNReal.ofReal_le_ofReal
  exact sqrtEntropy_linearLocalizedBall_le hn hd x hε hδ hinj
end LeastSquares
