-- Prove2me | solution 1 for CVQKD.Discrete.bobAmplitude_joint
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:11.631679+00:00
-- url     : https://prove2.me/submissions/6cbca724-2b6a-49c4-a801-67c95ad216fa

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_62.hex_f7.Thm_CVQKD_Components_bobDensity_aestronglyMeasurable_joint
import Theorems.hex_05.hex_d3.Thm_CVQKD_Discrete_coherent_measurable_ae
import Theorems.hex_c4.hex_55.Thm_CVQKD_Discrete_continuous_amplitude
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open MeasureTheory.Measure
open CVQKD
open CVQKD.Discrete
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}
variable {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem solution :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobAmplitude n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  let μ := (normalizedMeasure n η).prod (volume : Measure (Outcome n))
  have hb : ∀ᵐ p : ParameterMatrix × Outcome n ∂μ, (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n h1)
  have hc : AEStronglyMeasurable
      (fun p : ParameterMatrix × Outcome n => componentVector n p.1) μ :=
    (physicalEveEquiv n).continuous.comp_aestronglyMeasurable
      (coherent_measurable_ae (by omega : 0 < n) Prod.fst measurable_fst hb)
  have hconj : Continuous (conjugateFiniteCopyOutcome n) :=
    (CVQKD.Parallel.SourceReplacement.conjugationIsometry n).continuous
  have hm : AEStronglyMeasurable
      (fun p : ParameterMatrix × Outcome n => finiteCopyBobVector n p.1 p.2) μ := by
    have hu := (finiteCopyBobSplit n).continuous.comp_aestronglyMeasurable hc
    let B := EveSpace (Occupation (Fin n)) (EveSpace (Occupation (Fin n)) (CanonicalCopy n))
    have ht : Continuous (fun p : Outcome n × B =>
        eveBra (opticalCoherent (conjugateFiniteCopyOutcome n p.1)) p.2) :=
      (continuous_eveBra.comp (continuous_opticalCoherent.comp
        (hconj.comp continuous_fst))).clm_apply continuous_snd
    have h2 : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => p.2) μ :=
      continuous_snd.aestronglyMeasurable
    have hz := ht.comp_aestronglyMeasurable (h2.prodMk hu)
    apply hz.congr
    exact Eventually.of_forall (fun _ => rfl)
  have ht := traceCLM.continuous.comp_aestronglyMeasurable
    (bobDensity_aestronglyMeasurable_joint n hn h0 h1)
  have hg : AEStronglyMeasurable
      (fun p : ParameterMatrix × Outcome n => gaussianDensity n (bobVariance p.1) p.2) μ :=
    ht.congr (hb.mono fun p hp => bobDensity_trace n (by omega) p.1 hp p.2)
  have hj := (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id :
      Continuous (fun x : ℝ => Real.pi ^ n * x)))).comp_aestronglyMeasurable hg
  have hv := continuous_amplitude.comp_aestronglyMeasurable
    (hj.aemeasurable.inv.aestronglyMeasurable.smul hm)
  apply hv.congr
  exact Eventually.of_forall (fun _ => rfl)
