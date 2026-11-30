-- Prove2me | solution 1 for RMT.matrixBernstein_upperTail_le_of_optimized_trace_mgf_bound_of_summands_isHermitian_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:37.160206+00:00
-- url     : https://prove2.me/submissions/9adb6b37-d93c-478d-859f-d2278345d146

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_d0.hex_04.Thm_RMT_matrixBernsteinVarianceProxy_nonneg
import Theorems.hex_94.hex_e0.Thm_RMT_matrixBernsteinOptimizingLambda_nonneg
import Theorems.hex_f1.hex_c4.Thm_RMT_matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda
import Theorems.hex_51.hex_cf.Thm_RMT_matrixBernstein_upperTail_trace_exp_dominates_ae_of_summands_isHermitian_ae
import Theorems.hex_24.hex_ff.Thm_RMT_matrixBernstein_trace_exp_nonneg_ae_of_summands_isHermitian_ae

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (hmgf :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
              matrixBernsteinVarianceProxy μ X)) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  have hlambda_nonneg :
      0 ≤ matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t :=
    matrixBernsteinOptimizingLambda_nonneg
      (matrixBernsteinVarianceProxy_nonneg μ X) hK ht
  exact matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda
    hn X μ hσ hK ht
    (matrixBernstein_trace_exp_nonneg_ae_of_summands_isHermitian_ae
      (μ := μ) hX_symmetric
      (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))
    htrace_int
    (matrixBernstein_upperTail_trace_exp_dominates_ae_of_summands_isHermitian_ae
      (μ := μ) hn hX_symmetric hlambda_nonneg)
    hmgf
end RMT
