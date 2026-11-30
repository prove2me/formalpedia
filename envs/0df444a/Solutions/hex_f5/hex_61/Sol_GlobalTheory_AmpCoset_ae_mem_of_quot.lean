-- Prove2me | solution 1 for GlobalTheory.AmpCoset.ae_mem_of_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:47:26.215322+00:00
-- url     : https://prove2.me/submissions/830c752b-3a90-4a4a-87d7-207c8d628cde

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_3e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCosetStatement
import Definitions.hex_e6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselAmplitudeIndependentOfQuotientMeasureStatement
import Definitions.hex_b9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoicesStatement
import Definitions.hex_d6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCharactersAgreeCommonStabiliser
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_5b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsNormSqAmplitudeDoubleCosetInvariant
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d9.hex_88.Thm_GlobalTheory_SgInf_isClosedSub_GG
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_SgInf_isUnit_det_of_mem_GG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.AmpCoset
variable {k r : ℕ}
namespace GlobalTheory.AmpCoset
theorem _root_.solution {μG μR ν : Measure (Mt k r)} {R : Set (Mat k r)} (hR : R ⊆ GG k r)
    (hG : IsHaarOn (GG k r) μG) (hμ : IsHaarOn R μR) (h : IsQuotMeas μG μR ν) :
    ∀ᵐ x ∂ν, Matrix.of x ∈ GG k r := by
  obtain ⟨-, gc, -, gm, gi⟩ := isClosedSub_GG (k := k) (r := r)
  set B : Set (Mt k r) := {x | Matrix.of x ∉ GG k r} with hB
  have hof : Continuous (fun y : Mt k r => (Matrix.of y : Mat k r)) := continuous_id
  have mB : MeasurableSet B := (gc.preimage hof).measurableSet.compl
  have h1 := h (B.indicator 1) (measurable_one.indicator mB)
  rw [lintegral_indicator_one mB, hG.2.2.1] at h1
  have h2 : ∫⁻ x, B.indicator (fun _ => μR Set.univ) x ∂ν ≤ 0 := by
    rw [h1]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, ← lintegral_one]
      refine (lintegral_congr_ae ?_).le
      filter_upwards [(ae_iff.2 hμ.2.2.1 : ∀ᵐ s ∂μR, Matrix.of s ∈ R)] with s hs
      rw [Set.indicator_of_mem]
      · rfl
      · intro hsx
        have := gm _ (gi _ (hR hs)) _ hsx
        exact hx (Matrix.nonsing_inv_mul_cancel_left (Matrix.of s) (Matrix.of x) (isUnit_det_of_mem_GG (hR hs)) ▸ this)
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  rw [lintegral_indicator_const mB, nonpos_iff_eq_zero, mul_eq_zero, Measure.measure_univ_eq_zero] at h2
  exact ae_iff.2 (h2.resolve_left hμ.2.1)
end GlobalTheory.AmpCoset
