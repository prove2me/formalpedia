-- Prove2me | solution 1 for CVQKD.V035.integrated_finite_key_security
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:32:40.576368+00:00
-- url     : https://prove2.me/submissions/e4e759ba-150b-4bc0-944f-7b3f114d3794

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_85.hex_13.Def_CVQKD_Batched_Theorem
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_d8.hex_b5.Def_CVQKD_Compat_QuantumInfoGauss
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_7d.hex_0e.Def_CVQKD_HolevoScore_Certificate
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_1f.hex_8b.Def_CVQKD_HolevoScore_Kernel_Adapter
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
import Definitions.hex_c7.hex_e9.Def_CVQKD_HolevoScore_MajorantGradient
import Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
import Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
import Definitions.hex_8a.hex_5a.Def_CVQKD_HolevoScore_NormalizedRounding
import Definitions.hex_3a.hex_b7.Def_CVQKD_HolevoScore_Protocol
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_18.hex_ae.Def_CVQKD_SecondSimplification_ProjectedReduction
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_ae.hex_b7.Def_CVQKD_V035Parallel_Classical_Extraction
import Definitions.hex_da.hex_94.Def_CVQKD_V035Parallel_Optical_Recovery
import Definitions.hex_21.hex_d8.Def_CVQKD_V035_GaussianInterface
import Definitions.hex_01.hex_97.Def_CVQKD_V035_Protocol
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
import Theorems.hex_2e.hex_ca.Thm_CVQKD_Batched_fullRecord_joint_key_abort
import Theorems.hex_b8.hex_9f.Thm_CVQKD_Batched_nativeActualFlaggedState_eq
import Theorems.hex_73.hex_d3.Thm_CVQKD_Batched_nativeIdealFlaggedState_eq
import Theorems.hex_53.hex_fb.Thm_CVQKD_Batched_native_correctness
import Theorems.hex_44.hex_9c.Thm_CVQKD_Channels_mixedPMDensity_positive
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_c0.hex_5e.Thm_CVQKD_Integration_actual_covariance_measurable
import Theorems.hex_d8.hex_0f.Thm_CVQKD_SecondSimplification_mixedPMDensity_integrable_traceLimit
import Theorems.hex_14.hex_3d.Thm_CVQKD_SecondSimplification_mixedPMDensity_trace_traceLimit
import Theorems.hex_e9.hex_f0.Thm_CVQKD_V035_eve_nontrivial_of_attack
import Theorems.hex_6b.hex_5d.Thm_CVQKD_V035_normalized_fullRecordProperties
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

/-! Integrated v0.35 native prepare-and-measure joint-key security.
The Gaussian pointwise certificate, actual full-record optical construction,
and contributed general classical extraction theorem are composed explicitly. The test is normalised,
the strictly positive Holevo multiplier remains in the cap, and the global
analytic inequality is discharged by the constructed, symbolically rounded
tangent witness. Both keys, Eve, actual public marginal and abort outputs are
the existing literal batched output, not a surrogate accepted-only state. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.V035
open CVQKD.HolevoScore CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Components CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability CVQKD.Security CVQKD.Integration CVQKD.Energy
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.V035.Protocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem solution
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : StrictPhysical reference)
    (kappaH c : ℝ) (hkappaH : 0 < kappaH)
    (hc : explicitIntercept reference ≤ c)
    (hround : ((P.data.score.scale kappaH).difference (explicitGradient reference)).psd)
    (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2*n - n*chiBar - m - r - Batched.deltaFin n cutoff η t -
      2*Real.logb 2 (1/εPA)) :
    (1/2 : ℝ) * ‖Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash -
      Batched.nativeIdealFlaggedState P.data.toKernel sourceParameter attack p hash‖ ≤
        Batched.epsilonRed n cutoff η P.data.A P.data.B t u + (2 : ℝ)^(-(r : ℤ)) + εPA/2 ∧
    Batched.outputMismatchMass P.data.toKernel
      (Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash) ≤
        (2 : ℝ)^(-(r : ℤ)) := by
  have : Nontrivial E := eve_nontrivial_of_attack n sourceParameter attack
  let := normalizedMeasure_probability n P.data.toKernel.four_le_n hη0 hη1
  obtain ⟨W, σ, resource⟩ := normalized_fullRecordProperties P sourceParameter attack
    cutoff η hη0 hη1 herr t u chiBar ht hu hun reference href kappaH c hkappaH hc hround hcap
  have hwidth : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < bobVariance Λ :=
    (ae_parameter_posDef n hη1).mono (fun Λ hΛ =>
      lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  have hlen' : (ell : ℝ) ≤ 2*n - (n*chiBar+Batched.deltaFin n cutoff η t) - m - r -
      2*Real.logb 2 (1/εPA) := by linarith
  have hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => W (x,y)) volume) ≤
        (2 : ℝ)^(n*chiBar+Batched.deltaFin n cutoff η t) •
          operator (gaussianEveReference n bobVariance σ (normalizedMeasure n η) y) :=
    resource.marginal_le
  have hsec := Batched.fullRecord_joint_key_abort P.data.toKernel
    actual_covariance_measurable.2.1 hwidth resource.component_measurable
    (resource.component_subnormalized.mono (fun _ h => h.1))
    (resource.component_subnormalized.mono (fun _ h => h.2))
    (CVQKD.Channels.mixedPMDensity n sourceParameter attack) W
    (mixedPMDensity_integrable_traceLimit n sourceParameter attack) resource.witness_integrable
    (Eventually.of_forall (CVQKD.Channels.mixedPMDensity_positive n sourceParameter attack))
    resource.witness_positive
    (le_of_eq (mixedPMDensity_trace_traceLimit n sourceParameter attack)) resource.witness_mass
    (n*chiBar+Batched.deltaFin n cutoff η t)
    (Batched.epsilonRed n cutoff η P.data.A P.data.B t u)
    resource.error_le hdom p hp hash hh ell hcard εPA hε hlen'
  refine ⟨?_, Batched.native_correctness P.data.toKernel sourceParameter attack p hp hash⟩
  rw [Batched.nativeActualFlaggedState_eq, Batched.nativeIdealFlaggedState_eq]
  exact hsec
