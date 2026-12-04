-- Prove2me | solution 1 for GlobalTheory.FieldSize.WeberIn.numberField_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:19:25.906283+00:00
-- url     : https://prove2.me/submissions/5ad07e17-3927-4d72-b1a1-300d45e5b577

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
import Definitions.hex_17.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PrincipalRayPrimesSplitCompletelyWeberValuesStatement
import Definitions.hex_25.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompleteSplittingCompositumDegreeOnePrimeStatement
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_26.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetOfContainsRayFi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.WeberIn
namespace GlobalTheory.FieldSize.WeberIn
theorem _root_.solution (K L : IntermediateField ℚ ℂ) [NumberField L] (S : Set ℂ)
    [NumberField (IntermediateField.adjoin K S)] : NumberField (IntermediateField.adjoin L S) := by
  have h1 : FiniteDimensional ℚ ((IntermediateField.adjoin K S).restrictScalars ℚ) :=
    (inferInstance : FiniteDimensional ℚ (IntermediateField.adjoin K S))
  have hle : IntermediateField.adjoin ℚ S ≤ (IntermediateField.adjoin K S).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin K S)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have h3 : FiniteDimensional ℚ ((IntermediateField.adjoin L S).restrictScalars ℚ) := by
    have e := IntermediateField.restrictScalars_adjoin_eq_sup ℚ L S
    have h5 : FiniteDimensional ℚ (L ⊔ IntermediateField.adjoin ℚ S : IntermediateField ℚ ℂ) := inferInstance
    rw [← e] at h5
    exact h5
  have h4 : FiniteDimensional ℚ (IntermediateField.adjoin L S) := h3
  exact NumberField.mk
end GlobalTheory.FieldSize.WeberIn
