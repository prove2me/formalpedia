-- Prove2me | Theorems.hex_01.hex_3c.Thm_GlobalTheory_T_etaleCechAugmentation_equiv_of_section
-- name    : GlobalTheory.T.etaleCechAugmentation_equiv_of_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:45:30.104169+00:00
-- url     : https://prove2.me/theorems/013cfc7a-fd7d-5684-958d-c37960d20e84
-- title:
--   T: etale Cech Augmentation equiv of section
-- statement:
--   The T construction uses the etale Cech Augmentation equiv of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechAugmentationEquivOfSectionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechAugmentationEquivOfSectionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_10.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationEquivOfSection
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationEquivOfSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleCechAugmentation_equiv_of_section : ∀ (R : Type) [CommRing R] (F : Shv R) (Y X : Scheme.{0}) (f : Y ⟶ X) (s : X ⟶ Y), s ≫ f = 𝟙 X → Eqv R (cechAug f) F := by sorry
