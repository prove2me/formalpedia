-- Prove2me | solution 1 for LeastSquares.mem_l1LocalizedImage_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:26.196191+00:00
-- url     : https://prove2.me/submissions/5d9e922f-752d-47d2-ad19-8f320d45af26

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
namespace LeastSquares
theorem _root_.solution {x : Fin n → EuclideanSpace ℝ (Fin d)} {R δ : ℝ}
    {v : EmpiricalSpace n} :
    v ∈ l1LocalizedImage x R δ ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
      empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) ≤ δ ∧
      v = fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i) := Iff.rfl
end LeastSquares
