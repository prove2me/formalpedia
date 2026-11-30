-- Prove2me | Theorems.hex_0c.hex_89.Thm_GlobalTheory_KZ_MobLaws_im_mob
-- name    : GlobalTheory.KZ.MobLaws.im_mob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:40:03.918458+00:00
-- url     : https://prove2.me/theorems/0c89b9e0-edab-483f-a147-2ebc99a21867
-- title:
--   Mob Laws: im mob
-- statement:
--   The Mob Laws construction uses the im mob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlTwoPosRatMobiusBasicLaws.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlTwoPosRatMobiusBasicLaws.lean#L27-L36

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MobLaws

theorem GlobalTheory.KZ.MobLaws.im_mob (g : GQ) (z : ℂ) : (mob g z).im =
    (ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 : ℚ) * z.im /
      Complex.normSq ((ent g 1 0 : ℂ) * z + (ent g 1 1 : ℂ)) := by sorry
