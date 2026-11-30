-- Prove2me | solution 1 for RMT.matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:50.146922+00:00
-- url     : https://prove2.me/submissions/e1c6a772-d830-472a-8901-95a1b12e1498

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_14.hex_23.Thm_RMT_matrixBernstein_trace_exp_abs_le_ae_of_summands_isHermitian_norm_bound
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


attribute [local simp] RMT.matrixLargestEigenvalue_of_isHermitian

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
    {n N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (h_integrable : ∀ i, Integrable (X i) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ := by
  classical
  have hsum_integrable : Integrable (fun ω => matrixBernsteinSum X ω) μ := by
    unfold matrixBernsteinSum
    exact integrable_finsetSum Finset.univ fun i _ => h_integrable i
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  have hsmul :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => l • A) :=
    continuous_const_smul l
  have hexp :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => NormedSpace.exp A) :=
    NormedSpace.exp_continuous
  have htrace :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => Matrix.trace A) := by
    fun_prop
  have hmeas :
      AEStronglyMeasurable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ :=
    (htrace.comp (hexp.comp hsmul)).comp_aestronglyMeasurable
      hsum_integrable.aestronglyMeasurable
  exact Integrable.of_bound hmeas ((n : ℝ) * Real.exp (|l| * ((N : ℝ) * K)))
    (matrixBernstein_trace_exp_abs_le_ae_of_summands_isHermitian_norm_bound
      (X := X) hX_symmetric h_norm_bound)
end RMT
