-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:04.098828+00:00
-- url     : https://prove2.me/submissions/38a847b5-d32b-4a3f-816f-f0c170bd653a

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! Finite classical outputs are finite-indexed families of the existing
`HermitianTC E`. A kernel acts on the full retained continuous record, and the
same explicit positive integral is used for a real state and its witness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X I E : Type*} [MeasurableSpace X] [Fintype I]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel

theorem solution (K : FiniteClassicalKernel X I)
    {f : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    (∑ i, realTrace (K.mapDensity f μ i)) ≤ ∫ x, realTrace (f x) ∂μ := by
  have hti (i : I) : Integrable (fun x => K.weight i x * realTrace (f x)) μ := by
    have h := traceCLM.integrable_comp (K.integrable_weighted hf i)
    change Integrable (fun x => realTrace (selectedDensity (K.weight i) f x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  calc
    _ = ∑ i, ∫ x, K.weight i x * realTrace (f x) ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mapDensity, densityIntegral_trace (K.integrable_weighted hf i)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hp)]
      simp only [selectedDensity, map_smul, smul_eq_mul]
    _ = ∫ x, ∑ i, K.weight i x * realTrace (f x) ∂μ :=
      (integral_finsetSum _ (fun i _ => hti i)).symm
    _ ≤ ∫ x, realTrace (f x) ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hti i))
        (traceCLM.integrable_comp hf)
      filter_upwards [hp] with x hx
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (K.total_le_one x) hx.trace_nonneg).trans_eq
        (one_mul _)
