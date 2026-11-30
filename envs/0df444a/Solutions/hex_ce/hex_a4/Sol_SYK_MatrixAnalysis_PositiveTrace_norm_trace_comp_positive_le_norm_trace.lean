-- Prove2me | solution 1 for SYK.MatrixAnalysis.PositiveTrace.norm_trace_comp_positive_le_norm_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:11.973272+00:00
-- url     : https://prove2.me/submissions/6efb5f41-8bd2-4801-9197-a8fe911528ec

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_21.hex_2e.Thm_SYK_MatrixAnalysis_PositiveTrace_norm_trace_comp_positive_le

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open SYK SYK.MatrixAnalysis SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
namespace SYK.MatrixAnalysis.PositiveTrace
theorem _root_.solution (P B : E →ₗ[𝕜] E)
    (hP : P.IsPositive) :
    ‖LinearMap.trace 𝕜 E (B ∘ₗ P)‖ ≤
      ‖B.toContinuousLinearMap‖ * ‖LinearMap.trace 𝕜 E P‖ := by
  have hsum : 0 ≤ ∑ i : Fin (Module.finrank 𝕜 E),
      hP.isSymmetric.eigenvalues rfl i :=
    Finset.sum_nonneg (fun i _ => hP.nonneg_eigenvalues rfl i)
  have hnorm : ‖LinearMap.trace 𝕜 E P‖ =
      ∑ i : Fin (Module.finrank 𝕜 E), hP.isSymmetric.eigenvalues rfl i := by
    rw [hP.isSymmetric.trace_eq_sum_eigenvalues rfl,
      RCLike.norm_ofReal, abs_of_nonneg hsum]
  rw [hnorm]
  exact norm_trace_comp_positive_le P B hP
end SYK.MatrixAnalysis.PositiveTrace
