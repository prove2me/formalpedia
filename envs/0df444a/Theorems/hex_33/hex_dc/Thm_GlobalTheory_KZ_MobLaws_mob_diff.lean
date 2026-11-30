-- Prove2me | Theorems.hex_33.hex_dc.Thm_GlobalTheory_KZ_MobLaws_mob_diff
-- name    : GlobalTheory.KZ.MobLaws.mob_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:40:53.169347+00:00
-- url     : https://prove2.me/theorems/33dc6696-2e37-595f-b9fe-9b8bc5d30f3d
-- title:
--   Mob Laws: mob diff
-- statement:
--   The Mob Laws construction uses the mob diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlTwoPosRatMobiusBasicLaws.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlTwoPosRatMobiusBasicLaws.lean#L62-L67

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

theorem GlobalTheory.KZ.MobLaws.mob_diff (g : GQ) : DifferentiableOn ℂ (mob g) Hs := by sorry
