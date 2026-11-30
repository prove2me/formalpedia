-- Prove2me | Theorems.hex_0c.hex_1b.Thm_GlobalTheory_T_quasiIso_extendScalars_tateTwist_augmentation
-- name    : GlobalTheory.T.quasiIso_extendScalars_tateTwist_augmentation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:29:05.920268+00:00
-- url     : https://prove2.me/theorems/0c1bdfaa-d5cb-5931-a567-ff36b764b5d6
-- title:
--   T: quasi Iso extend Scalars tate Twist augmentation
-- statement:
--   The T construction uses the quasi Iso extend Scalars tate Twist augmentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoExtendScalarsTateTwistAugmentationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoExtendScalarsTateTwistAugmentationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoExtendScalarsTateTwistAugmentation
import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_fc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoExtendScalarsTateTwistAugmentationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quasiIso_extendScalars_tateTwist_augmentation : ∀ (Q q : ℕ) [NeZero Q] (hq : q ∣ Q) (i : ℤ), QuasiIso (extAug (ZMod.castHom hq (ZMod q)) (tw Q i)) := by sorry
