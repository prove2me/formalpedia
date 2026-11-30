-- Prove2me | solution 1 for RMT.matrixBernstein_upperTail_le_of_trace_exp_variance_bound_at_optimizingLambda
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:12.393831+00:00
-- url     : https://prove2.me/submissions/3340851a-7021-42f5-9a37-6708fd0dcbfa

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_1e.hex_7e.Thm_RMT_matrixBernsteinVarianceMatrix_isHermitian_ae
import Theorems.hex_07.hex_46.Thm_RMT_matrixBernsteinMgfRate_nonneg
import Theorems.hex_35.hex_c1.Thm_RMT_matrixBernsteinMgfRate_den_optimizingLambda_pos
import Theorems.hex_20.hex_b4.Thm_RMT_matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound
import Theorems.hex_f0.hex_14.Thm_RMT_matrixBernstein_upperTail_le_of_optimized_trace_mgf_bound_of_summands_isHermitian_ae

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
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (htrace_bound :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              matrixBernsteinVarianceMatrix μ X))) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  have hV : (matrixBernsteinVarianceMatrix μ X).IsHermitian :=
    matrixBernsteinVarianceMatrix_isHermitian_ae h_square_integrable hX_symmetric
  have hg :
      0 ≤ matrixBernsteinMgfRate K
        (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) :=
    matrixBernsteinMgfRate_nonneg
      (le_of_lt
        (matrixBernsteinMgfRate_den_optimizingLambda_pos
          (σ_sq := matrixBernsteinVarianceProxy μ X) hσ hK ht))
  have hmgf :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
              matrixBernsteinVarianceProxy μ X) :=
    matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound
      μ X hV hg htrace_bound
  exact matrixBernstein_upperTail_le_of_optimized_trace_mgf_bound_of_summands_isHermitian_ae
    hn X μ hσ hK ht hX_symmetric htrace_int hmgf
end RMT
