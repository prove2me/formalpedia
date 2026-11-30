-- Prove2me | Theorems.hex_07.hex_98.Thm_P2M_GlobalTheory_DualIndex_absNorm_eq_index__7a21caa677fb
-- name    : P2M_GlobalTheory_DualIndex_absNorm_eq_index__7a21caa677fb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:27:57.649554+00:00
-- url     : https://prove2.me/theorems/07985ad7-f514-5d4d-9c25-8d04bc45f3fc
-- title:
--   P2 M Global Theory Dual Index abs Norm eq index  7a21caa677fb: P2 M Global Theory Dual Index abs Norm eq index  7a21caa677fb
-- statement:
--   The P2 M Global Theory Dual Index abs Norm eq index  7a21caa677fb construction uses the P2 M Global Theory Dual Index abs Norm eq index  7a21caa677fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGramDetEqIndex.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGramDetEqIndex.lean#L14-L16

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGramDetEqIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.DualIndex

theorem P2M_GlobalTheory_DualIndex_absNorm_eq_index__7a21caa677fb {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) :
    Ideal.absNorm I = I.toAddSubgroup.index := by sorry

alias «GlobalTheory».«DualIndex».«absNorm_eq_index'» := P2M_GlobalTheory_DualIndex_absNorm_eq_index__7a21caa677fb
