-- Prove2me | Theorems.hex_30.hex_d8.Thm_UpperTheory_locallyFinite_of_algMod_criterion
-- name    : UpperTheory.locallyFinite_of_algMod_criterion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:10.654378+00:00
-- url     : https://prove2.me/theorems/30d8efbb-bb6c-5329-a02a-0c7c5b56432c
-- title:
--   Upper Theory: locally Finite of alg Mod criterion
-- statement:
--   The Upper Theory construction uses the locally Finite of alg Mod criterion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LocallyFiniteOfAlgModCriterion.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LocallyFiniteOfAlgModCriterion.lean#L6-L41

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_50.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocallyFiniteOfAlgModCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

theorem UpperTheory.locallyFinite_of_algMod_criterion :
    ∀ (X Y : Type) [MeasurableSpace X] (μ : Measure X) (V : Submodule ℂ (Y → ℂ)), FiniteDimensional ℂ V → ∀ F : X → Y → ℂ, (∀ x, F x ∈ V) → (∀ y, Integrable (fun x => F x y) μ) → (fun y => ∫ x, F x y ∂μ) ∈ V := by sorry
