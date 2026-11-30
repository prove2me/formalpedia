-- Prove2me | solution 1 for RMT.matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:39:11.353787+00:00
-- url     : https://prove2.me/submissions/52142547-9fa3-4bd5-9d33-511c635a9933

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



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
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (h_X_int : Integrable (X i) μ)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (H + l • X i ω))) μ := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  let s : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) K
  have hs : IsCompact s := by
    simpa [s] using
      (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) K)
  have hinside :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => H + l • A) :=
    continuous_const.add (continuous_const_smul l)
  have hexp :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => NormedSpace.exp A) :=
    NormedSpace.exp_continuous
  have htrace :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => Matrix.trace A) := by
    fun_prop
  have hcont :
      Continuous
        (fun A : Matrix (Fin n) (Fin n) ℝ =>
          Matrix.trace (NormedSpace.exp (H + l • A))) :=
    htrace.comp (hexp.comp hinside)
  rcases hs.exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
  have hmeas :
      AEStronglyMeasurable
        (fun ω => Matrix.trace (NormedSpace.exp (H + l • X i ω))) μ :=
    hcont.comp_aestronglyMeasurable h_X_int.aestronglyMeasurable
  exact Integrable.of_bound hmeas C
    (h_norm_bound.mono fun ω hω => by
      exact hC (X i ω) (by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hω))
end RMT
