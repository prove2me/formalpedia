-- Prove2me | solution 1 for CVQKD.SecondSimplification.cutoffProjectedReduction
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:27:18.000008+00:00
-- url     : https://prove2.me/submissions/411fbebd-332d-48a4-bdc5-838028b57fdf

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_b8.hex_73.Def_CVQKD_Amplitude_ReductionSharp
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_2a.hex_da.Def_CVQKD_SecondSimplification_ProjectedRecovery
import Definitions.hex_18.hex_ae.Def_CVQKD_SecondSimplification_ProjectedReduction
import Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
import Theorems.hex_9b.hex_fa.Thm_CVQKD_Amplitude_ae_swap_fibers
import Theorems.hex_a0.hex_fd.Thm_CVQKD_Parallel_Reconciliation_gaussianEveJoint_positive
import Theorems.hex_9f.hex_0a.Thm_CVQKD_SecondSimplification_controlledImage_projectedCanonical
import Theorems.hex_30.hex_cd.Thm_CVQKD_SecondSimplification_densityIntegral_positive_map
import Theorems.hex_32.hex_a4.Thm_CVQKD_SecondSimplification_gaussianEveJoint_integrable_subnormal
import Theorems.hex_7c.hex_13.Thm_CVQKD_SecondSimplification_projectedAmplitudeWitness
import Theorems.hex_9e.hex_d2.Thm_CVQKD_VirtualSymmetry_controlledImage_error_integral_le
import Theorems.hex_1b.hex_53.Thm_CVQKD_VirtualSymmetry_controlledImage_integrable
import Theorems.hex_34.hex_95.Thm_CVQKD_VirtualSymmetry_controlledImage_marginal_le
import Theorems.hex_06.hex_5c.Thm_CVQKD_VirtualSymmetry_controlledImage_positive
import Theorems.hex_ff.hex_3b.Thm_CVQKD_VirtualSymmetry_controlledImage_trace_integral
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability
import Theorems.hex_1e.hex_c4.Thm_CVQKD_VirtualSymmetry_physicalRecovery_transport_capabilities

noncomputable section

/-! The complete recovered full-record resource with a subnormalised
auxiliary reference. Gaussian integrability and finite leakage follow from the
proved component mass cap; redundant normalization fields are not assumed. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude CVQKD.Energy CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

theorem solution
    (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (ε b : ℝ) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    SubnormalResourceConclusion n K η b (2 * Real.sqrt (deFinettiCoefficient n K η * ε))
      A cert.width (ofPositive ρ hρ) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  obtain ⟨e0, he0⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
  let Φ := physicalRecoveryCLM n K ρ hρ hs e0 he0
  let U := (fixedEnsemble n K).unitary
  let σ := projectedReference n K cert
  let Ψ := discardedMap Φ
  obtain ⟨W, hi, hp, hm, he, hd⟩ := projectedAmplitudeWitness n hn K hη0 hη1 herr hA cert ρ hρ hs ht
  obtain ⟨hΦ, hΦt, hΦc⟩ := physicalRecovery_transport_capabilities n K ρ hρ hs e0 he0
  have hΨ : ∀ T, Positive T → Positive (Ψ T) := fun _ h => discardedMap_positive Φ hΦ h
  have hΨt : ∀ T, Positive T → realTrace (Ψ T) = realTrace T := fun _ h => discardedMap_trace Φ hΦt h
  have hσ := projectedReference_measurable n K cert
  have hσn := projectedReference_subnormal n K cert
  have hσp := hσn.mono (fun _ h => h.1)
  have hσt := hσn.mono (fun _ h => h.2)
  have hci := controlledImage_integrable n U Φ hi
  have hcp := controlledImage_positive n U Φ hΦ hp
  have hcm : (∫ z, realTrace (controlledImage n U Φ W z) ∂recordMeasure n) ≤ 1 := by
    change (∫ z, realTrace (controlledImage n U Φ W z) ∂volume.prod volume) ≤ 1
    rw [controlledImage_trace_integral n U Φ hΦt hi hp]
    exact hm
  have hinv (j : Flag n K) (z : Records n) :
      z ∈ A ↔ (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A := by
    simpa only [MeasurableEquiv.apply_symm_apply] using hAi ((fixedEnsemble n K).unitary j)
      ((recordAction n ((fixedEnsemble n K).unitary j)).symm z)
  have hactual (z : Records n) : controlledImage n U Φ
      (projectedCanonicalDensity n K A (ofPositive ρ hρ)) z = acceptedDensity n A (ofPositive ρ hρ) z :=
    controlledImage_projectedCanonical n K ρ hρ hs e0 he0 A hinv z
  have herror := (controlledImage_error_integral_le n U Φ hΦ hΦt hΦc
    (projectedCanonicalDensity_integrable n K hA _) hi).trans he
  have hj := gaussianEveJoint_integrable_subnormal n cert.width_measurable cert.width_positive hσ hσp hσt
  have hjp := gaussianEveJoint_positive n cert.width_positive hσp
  have href : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      Ψ (finiteGaussianReference n cert.width σ (normalizedMeasure n η) y) =
        mixedReference n η cert.width (fun Λ => Ψ (σ Λ)) y := by
    filter_upwards [hj.prod_left_ae, ae_swap_fibers hjp] with y hiy hpy
    have ht := densityIntegral_positive_map Ψ hΨ hiy hpy
    rw [densityIntegral_eq_bochner hiy hpy] at ht
    simpa only [map_smul, finiteGaussianReference, mixedReference, σ] using ht.symm
  have hmargin := controlledImage_marginal_le n U Φ hΦ hΦc hi hp
    (finiteGaussianReference n cert.width σ (normalizedMeasure n η))
    (fun j y => finiteGaussianReference_invariant n cert.width σ (normalizedMeasure n η) (U j) y)
    (deFinettiCoefficient n K η * (2 : ℝ) ^ b) hd
  refine ⟨controlledImage n U Φ W, fun Λ => Ψ (σ Λ), hci, hcp, hcm,
    ((integrable_acceptedDensity n hA _).sub hci).norm, ?_,
    Ψ.continuous.comp_aestronglyMeasurable hσ, ?_, ?_⟩
  · simpa only [hactual, recordMeasure] using herror
  · filter_upwards [hσn] with Λ hΛ
    exact ⟨hΨ _ hΛ.1, (hΨt _ hΛ.1).trans_le hΛ.2⟩
  · filter_upwards [hmargin, href] with y hy hry
    rwa [hry] at hy
