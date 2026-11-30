-- Prove2me | solution 1 for Kyprianou.Ch03.chapterThreeMainResultsAndExercises
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T13:10:07.806046+00:00
-- url     : https://prove2.me/submissions/5aea4959-1207-48d2-b989-3e1d002e928b

import Mathlib
import Definitions.hex_29.hex_76.Def_Kyprianou_Ch03_ChapterCertification
import Definitions.hex_79.hex_79.Def_Kyprianou_Ch03_ReviewCoreCertification
import Definitions.hex_06.hex_8f.Def_Kyprianou_Ch03_ExerciseACertification
import Definitions.hex_18.hex_0f.Def_Kyprianou_Ch03_ExerciseBCertification
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_77.hex_d4.Thm_Kyprianou_Ch03_entranceAndHittingAreStoppingTimes
import Theorems.hex_73.hex_8b.Thm_Kyprianou_Ch03_timeReversalDuality
import Theorems.hex_f3.hex_de.Thm_Kyprianou_Ch03_supremumInfimumDuality
import Theorems.hex_0e.hex_17.Thm_Kyprianou_Ch03_exponentialMomentsIffLargeJumpIntegral
import Theorems.hex_1a.hex_81.Thm_Kyprianou_Ch03_submultiplicativeMomentsIffLargeJumpIntegral
import Theorems.hex_f1.hex_53.Thm_Kyprianou_Ch03_esscherChangeOfMeasurePreservesLevyAndTriplet
import Theorems.hex_66.hex_21.Thm_Kyprianou_Ch03_esscherOfSpectrallyNegativeLevy
import Theorems.hex_87.hex_ef.Thm_Kyprianou_Ch03_esscherDensityAtExtendedStoppingTime
import Theorems.hex_1d.hex_d4.Thm_Kyprianou_Ch03_upwardFirstPassageLaplaceTransform
import Theorems.hex_71.hex_ce.Thm_Kyprianou_Ch03_upwardPassageProbabilityAndDrift
import Theorems.hex_ef.hex_be.Thm_Kyprianou_Ch03_upwardPassageIsKilledSubordinator
import Theorems.hex_e3.hex_a8.Thm_Kyprianou_Ch03_esscherExponentialDensityConsistent
import Theorems.hex_4d.hex_e1.Thm_Kyprianou_Ch03_esscherFiniteHorizonMeasures
import Theorems.hex_06.hex_3b.Thm_Kyprianou_Ch03_spectrallyNegativeLevyCadlagModification
import Theorems.hex_c4.hex_44.Thm_Kyprianou_Ch03_upwardPassageZeroRootRightSlopeCriterion
import Theorems.hex_24.hex_b0.Thm_Kyprianou_Ch03_esscherCanonicalGlobalExtension
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_61.hex_2f.Thm_Kyprianou_Ch03_exercise32ReflectionsStrongMarkov
import Theorems.hex_a2.hex_70.Thm_Kyprianou_Ch03_exercise33SubmultiplicativeExponentialEnvelope
import Theorems.hex_73.hex_b6.Thm_Kyprianou_Ch03_exercise33SubmultiplicativeExamples
import Theorems.hex_95.hex_6c.Thm_Kyprianou_Ch03_exercise33StableFractionalMomentCriterion
import Theorems.hex_48.hex_e9.Thm_Kyprianou_Ch03_exercise34TemperedStableDecomposition
import Theorems.hex_d8.hex_8a.Thm_Kyprianou_Ch03_exercise35LaplaceExponentRegularity
import Theorems.hex_a4.hex_eb.Thm_Kyprianou_Ch03_exercise36SupremumAtIndependentExponentialTime
import Theorems.hex_b3.hex_d2.Thm_Kyprianou_Ch03_exercise37PositiveStableLaplaceAndVariation
import Theorems.hex_79.hex_b5.Thm_Kyprianou_Ch03_exercise34TemperedStableComponentRegimes
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

set_option autoImplicit false
open Kyprianou.Ch03


theorem solution :
  certificate_3_1 ∧
  certificate_3_2 ∧
  certificate_3_3 ∧
  certificate_3_4 ∧
  certificate_3_5 ∧
  certificate_3_6 ∧
  certificate_3_8 ∧
  certificate_3_9 ∧
  certificate_3_10 ∧
  certificate_3_11 ∧
  certificate_3_12 ∧
  certificate_3_13 ∧
  certificate_3_14 ∧
  reviewCoreCertification ∧
  exerciseGroupACertification ∧
  exerciseGroupBCertification := by
  exact ⟨
    Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime,
    Kyprianou.Ch03.quasiLeftContinuousAlongStoppingTimes,
    Kyprianou.Ch03.entranceAndHittingAreStoppingTimes,
    Kyprianou.Ch03.timeReversalDuality,
    Kyprianou.Ch03.supremumInfimumDuality,
    Kyprianou.Ch03.exponentialMomentsIffLargeJumpIntegral,
    Kyprianou.Ch03.submultiplicativeMomentsIffLargeJumpIntegral,
    Kyprianou.Ch03.esscherChangeOfMeasurePreservesLevyAndTriplet,
    Kyprianou.Ch03.esscherOfSpectrallyNegativeLevy,
    Kyprianou.Ch03.esscherDensityAtExtendedStoppingTime,
    Kyprianou.Ch03.upwardFirstPassageLaplaceTransform,
    Kyprianou.Ch03.upwardPassageProbabilityAndDrift,
    Kyprianou.Ch03.upwardPassageIsKilledSubordinator,
      ⟨Kyprianou.Ch03.esscherExponentialDensityConsistent, Kyprianou.Ch03.esscherFiniteHorizonMeasures, Kyprianou.Ch03.spectrallyNegativeLevyCadlagModification, Kyprianou.Ch03.upwardPassageZeroRootRightSlopeCriterion, Kyprianou.Ch03.esscherCanonicalGlobalExtension⟩,
      ⟨Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous, Kyprianou.Ch03.exercise32ReflectionsStrongMarkov, Kyprianou.Ch03.exercise33SubmultiplicativeExponentialEnvelope, Kyprianou.Ch03.exercise33SubmultiplicativeExamples, Kyprianou.Ch03.exercise33StableFractionalMomentCriterion⟩,
      ⟨Kyprianou.Ch03.exercise34TemperedStableDecomposition, Kyprianou.Ch03.exercise35LaplaceExponentRegularity, Kyprianou.Ch03.exercise36SupremumAtIndependentExponentialTime, Kyprianou.Ch03.exercise37PositiveStableLaplaceAndVariation, Kyprianou.Ch03.exercise34TemperedStableComponentRegimes⟩
  ⟩

