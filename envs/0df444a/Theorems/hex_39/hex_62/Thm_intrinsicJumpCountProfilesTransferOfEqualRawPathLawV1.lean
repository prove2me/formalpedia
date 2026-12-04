-- Prove2me | Theorems.hex_39.hex_62.Thm_intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
-- name    : intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:26:39.056805+00:00
-- url     : https://prove2.me/theorems/39629662-fcbe-53a0-9836-7c10682ec782
-- title:
--   Joint intrinsic jump count laws transfer with the Lévy path law
-- statement:
--   For two random paths with the same raw coordinate law and almost surely valid càdlàg paths, every countable profile of intrinsic marked jump counts on Borel sets has the same law. The valid-path set itself need not be measurable in the raw product space.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_04.hex_0f.Thm_traceSubtypeLawEqOfAmbientMapLawEqV1
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Theorems.hex_39.hex_08.Thm_nullMeasurableSectionEncardThresholdV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
    {Ω Ξ I : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Countable I]
    (P : Measure Ω) (Q : Measure Ξ) [IsFiniteMeasure P]
    (valid : (NNReal → ℝ) → Prop) (v₀ : Subtype valid)
    (hRight : ∀ f, valid f → ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ f, valid f → ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)))
    (hZero : ∀ f, valid f → Function.leftLim f 0 = f 0)
    (X : Ω → NNReal → ℝ) (Y : Ξ → NNReal → ℝ)
    (hmX : Measurable X) (hmY : Measurable Y)
    (hP : ∀ᵐ w ∂P, valid (X w)) (hQ : ∀ᵐ w ∂Q, valid (Y w))
    (hRaw : P.map X = Q.map Y)
    (B : I → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i)) :
    P.map (fun w i => Kyprianou.Ch04.pathJumpMeasure
      (fun t v => X v t) (fun t v => Function.leftLim (X v) t) w (B i)) =
    Q.map (fun w i => Kyprianou.Ch04.pathJumpMeasure
      (fun t v => Y v t) (fun t v => Function.leftLim (Y v) t) w (B i)) := by sorry
