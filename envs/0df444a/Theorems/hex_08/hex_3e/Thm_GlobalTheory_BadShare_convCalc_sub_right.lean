-- Prove2me | Theorems.hex_08.hex_3e.Thm_GlobalTheory_BadShare_convCalc_sub_right
-- name    : GlobalTheory.BadShare.convCalc_sub_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:35:45.090628+00:00
-- url     : https://prove2.me/theorems/083e94cf-240f-4b2f-a954-688d55d25269
-- title:
--   Bad Share: conv Calc sub right
-- statement:
--   The Bad Share construction uses the conv Calc sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GroupAlgebraOperatorConvolutionCalculus.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GroupAlgebraOperatorConvolutionCalculus.lean#L24-L26

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_96.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GroupAlgebraOperatorConvolutionCalculus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.BadShare.convCalc_sub_right (a b c : G → ℂ) : conv c (a - b) = conv c a - conv c b := by sorry
