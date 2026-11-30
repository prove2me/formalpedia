-- Prove2me | solution 1 for RMT.matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:46.277591+00:00
-- url     : https://prove2.me/submissions/048bdeb2-afd8-43b7-9454-9f6dad4d396a

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_8c.hex_34.Thm_RMT_matrixBernstein_optimizedTraceMgfBound_eq_oneSided
import Theorems.hex_8c.hex_34.Thm_RMT_matrixBernstein_upperTail_le_of_trace_mgf_bound

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ_sq K t : ℝ}
    (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (htrace_nonneg : 0 ≤ᵐ[μ]
      fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω)))
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω))) μ)
    (hdom : ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (matrixBernsteinOptimizingLambda σ_sq K t * t) ≤
          Matrix.trace
            (NormedSpace.exp
              (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω)))
    (hmgf :
      matrixBernsteinTraceMgf μ X (matrixBernsteinOptimizingLambda σ_sq K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
              σ_sq)) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n σ_sq K t := by
  have htail :=
    matrixBernstein_upperTail_le_of_trace_mgf_bound
      hn X μ
      (l := matrixBernsteinOptimizingLambda σ_sq K t)
      (t := t)
      (B := (n : ℝ) *
        Real.exp
          (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) * σ_sq))
      htrace_nonneg htrace_int hdom hmgf
  rwa [matrixBernstein_optimizedTraceMgfBound_eq_oneSided n hσ hK ht] at htail
end RMT
