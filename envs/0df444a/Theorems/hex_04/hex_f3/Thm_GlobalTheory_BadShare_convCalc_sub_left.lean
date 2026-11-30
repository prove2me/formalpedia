-- Prove2me | Theorems.hex_04.hex_f3.Thm_GlobalTheory_BadShare_convCalc_sub_left
-- name    : GlobalTheory.BadShare.convCalc_sub_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:35:46.960126+00:00
-- url     : https://prove2.me/theorems/04f3c80f-0d2d-4310-ba0c-1d3a0d5cd641
-- title:
--   Bad Share: conv Calc sub left
-- statement:
--   The Bad Share construction uses the conv Calc sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GroupAlgebraOperatorConvolutionCalculus.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GroupAlgebraOperatorConvolutionCalculus.lean#L20-L22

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

theorem GlobalTheory.BadShare.convCalc_sub_left (a b c : G → ℂ) : conv (a - b) c = conv a c - conv b c := by sorry
