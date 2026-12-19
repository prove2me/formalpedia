-- Prove2me | solution 1 for CVQKD.Discrete.contracted_facts
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:06.852675+00:00
-- url     : https://prove2.me/submissions/21d9bbcb-5fa4-4c77-9c2a-890bfbf92a54

import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_d6.hex_a9.Def_CVQKD_Discrete_Contracted_Reference
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_75.hex_e2.Thm_CVQKD_Components_eveMarginal_aestronglyMeasurable
import Theorems.hex_97.hex_8e.Thm_CVQKD_Discrete_completeReference_facts
import Theorems.hex_8d.hex_d8.Thm_CVQKD_Discrete_completeReference_meas

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable [SeparableSpace E]
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (D : Instrument (CanonicalCopy n) J E)
  (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
  (hmB : AEStronglyMeasurable B (normalizedMeasure n η)) (hB : ∀ Λ, ‖B Λ‖ ≤ 1)
include hn h0 h1 hmB hB
omit [SeparableSpace E]

theorem solution :
    AEStronglyMeasurable (contractedState D B) (normalizedMeasure n η) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, Positive (contractedState D B Λ)) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, realTrace (contractedState D B Λ) = 1) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ) := by
  have hm := eveMarginal_aestronglyMeasurable n hn h0 h1
  have hΛ := ae_parameter_posDef n h1 (η := η)
  have he := fun Λ h => completeReference_facts (B Λ) (hB Λ) _
    (eveMarginal_positive n (by omega) Λ h) (eveMarginal_trace n (by omega) Λ h)
  refine ⟨?_,hΛ.mono (fun Λ h => D.reference_positive (he Λ h).1),
    hΛ.mono (fun Λ h => (D.reference_trace _).trans (he Λ h).2.1),
    hΛ.mono (fun Λ h => lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ h))⟩
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  exact ((diagonalBlock j).continuous.comp D.apply.continuous).comp_aestronglyMeasurable
    (completeReference_meas hmB hm)
