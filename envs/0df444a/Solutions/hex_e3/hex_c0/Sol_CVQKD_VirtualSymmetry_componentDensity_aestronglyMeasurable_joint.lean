-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.componentDensity_aestronglyMeasurable_joint
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:39.237482+00:00
-- url     : https://prove2.me/submissions/3ec1dddd-9ff9-4359-8877-623e3c9f1b8a

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_3e.hex_cd.Thm_CVQKD_Heterodyne_continuous_rawDensity_joint
import Theorems.hex_c9.hex_53.Thm_CVQKD_Operator_ae_norm_normalizedCoherent
import Theorems.hex_5d.hex_e5.Thm_CVQKD_Operator_aestronglyMeasurable_normalizedCoherent
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

section
/-! Full coherent-mixture and retained-measurement interfaces used by the
canonical Gaussian comparison. The coherent family is never projected. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter

namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {H G X : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [MeasurableSpace X] {μ : Measure X}

end CVQKD.TraceClass.HermitianTC

namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

private theorem ae_norm_fullCoherent (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ‖normalizedCoherent n Λ‖ = 1 :=
  Measure.ae_smul_measure (ae_norm_normalizedCoherent n (by omega) hη1)
    ((ENNReal.ofReal (normalizingMass n η))⁻¹)

private theorem aestronglyMeasurable_fullCoherent (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1) :
    AEStronglyMeasurable (normalizedCoherent n) (normalizedMeasure n η) :=
  (aestronglyMeasurable_normalizedCoherent n (by omega) hη1).smul_measure _

private theorem integrable_fullCoherentHermitian (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun Λ => rankOneHermitian (normalizedCoherent n Λ)) (normalizedMeasure n η) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  apply (integrable_const (1 : ℝ)).mono'
    (continuous_rankOneHermitian.comp_aestronglyMeasurable
      (aestronglyMeasurable_fullCoherent n hn hη1))
  filter_upwards [ae_norm_fullCoherent n hn hη1] with Λ hΛ
  simp only [rankOneHermitian_norm, hΛ, one_pow, le_refl]

private theorem integrable_componentInput (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (componentInput n) (normalizedMeasure n η) :=
  (physicalToEve n).integrable_comp (integrable_fullCoherentHermitian n hn hη0 hη1)

section Measurement
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

end Measurement
end CVQKD.VirtualSymmetry
end

/-! Full coherent-mixture and retained-measurement interfaces used by the
canonical Gaussian comparison. The coherent family is never projected. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne
set_option maxHeartbeats 800000

theorem solution (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Records n => componentDensity n A p.1 p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  have hparam := (integrable_componentInput n hn hη0 hη1).aestronglyMeasurable.comp_fst
    (ν := recordMeasure n)
  have hz := (continuous_id : Continuous (fun z : Records n => z)).aestronglyMeasurable.comp_snd
    (μ := normalizedMeasure n η) (ν := recordMeasure n)
  have hm := (continuous_rawDensity_joint n).comp_aestronglyMeasurable (hparam.prodMk hz)
  have hms := hm.indicator (hA.preimage measurable_snd)
  convert hms using 1
  funext p
  by_cases hp : p.2 ∈ A
  · simp only [componentDensity, acceptedDensity, Set.indicator_of_mem hp,
      Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' A from hp)]
    rfl
  · simp only [componentDensity, acceptedDensity, Set.indicator_of_notMem hp,
      Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' A from hp)]
