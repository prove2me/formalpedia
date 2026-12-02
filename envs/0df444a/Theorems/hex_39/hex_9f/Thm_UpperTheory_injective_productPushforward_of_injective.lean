-- Prove2me | Theorems.hex_39.hex_9f.Thm_UpperTheory_injective_productPushforward_of_injective
-- name    : UpperTheory.injective_productPushforward_of_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:44:07.154504+00:00
-- url     : https://prove2.me/theorems/399f9f74-adff-5e7f-8e13-f75531690431
-- title:
--   Upper Theory: injective product Pushforward of injective
-- statement:
--   The Upper Theory construction uses the injective product Pushforward of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/InjectiveProductPushforwardOfInjective.lean#L226-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/InjectiveProductPushforwardOfInjective.lean#L226-L229

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_03.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_InjectiveProductPushforwardOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.injective_productPushforward_of_injective :
    ∀ (R : Type) [CommRing R] (W : Scheme.{0}) (J : Shv R) [Injective J], Injective ((pw R W).obj J) := by sorry
