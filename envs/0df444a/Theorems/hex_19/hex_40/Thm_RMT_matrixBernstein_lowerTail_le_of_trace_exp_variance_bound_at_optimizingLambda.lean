-- Prove2me | Theorems.hex_19.hex_40.Thm_RMT_matrixBernstein_lowerTail_le_of_trace_exp_variance_bound_at_optimizingLambda
-- name    : RMT.matrixBernstein_lowerTail_le_of_trace_exp_variance_bound_at_optimizingLambda
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:24.713877+00:00
-- url     : https://prove2.me/theorems/194027ad-e076-5d3c-87fc-b4d899a26777
-- title:
--   RMT: matrix Bernstein lower Tail le of trace exp variance bound at optimizing Lambda
-- statement:
--   The optimized lower-tail estimate from the variance-matrix trace bound for the signed family
--   `-X`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2154-L2193
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2154-L2193

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72

theorem RMT.matrixBernstein_lowerTail_le_of_trace_exp_variance_bound_at_optimizingLambda
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (htrace_bound_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              matrixBernsteinVarianceMatrix μ (fun i ω => -X i ω)))) :
    (μ (matrixBernsteinLowerTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ X) K t := by sorry
