-- Prove2me | Theorems.hex_09.hex_6a.Thm_P2M_GlobalTheory_ResGlue_red_sub__0516f57266d6
-- name    : P2M_GlobalTheory_ResGlue_red_sub__0516f57266d6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:13.241612+00:00
-- url     : https://prove2.me/theorems/096a1511-8a4c-53fa-bbe3-60687a31835e
-- title:
--   P2 M Global Theory Res Glue red sub  0516f57266d6: P2 M Global Theory Res Glue red sub  0516f57266d6
-- statement:
--   The P2 M Global Theory Res Glue red sub  0516f57266d6 construction uses the P2 M Global Theory Res Glue red sub  0516f57266d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFormResidueFieldData.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFormResidueFieldData.lean#L24-L26

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.ResGlue
variable {A : Type} [CommRing A]

theorem P2M_GlobalTheory_ResGlue_red_sub__0516f57266d6 {S : Subring A} {ϖ a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    red S ϖ (a - b) = red S ϖ a - red S ϖ b := by sorry

alias «GlobalTheory».«ResGlue».«red_sub'» := P2M_GlobalTheory_ResGlue_red_sub__0516f57266d6
