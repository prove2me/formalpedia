-- Prove2me | Theorems.hex_45.hex_df.Thm_GlobalTheory_BadShare_conv_tens2
-- name    : GlobalTheory.BadShare.conv_tens2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:33:38.17598+00:00
-- url     : https://prove2.me/theorems/45dfb4cf-e733-4cf9-a8f4-c003785bd328
-- title:
--   Bad Share: conv tens2
-- statement:
--   The Bad Share construction uses the conv tens2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExteriorTensorProductConvolutionCalculus.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExteriorTensorProductConvolutionCalculus.lean#L17-L24

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExteriorTensorProductConvolutionCalculus
import Theorems.hex_6b.hex_5c.Thm_GlobalTheory_BadShare_Basic_conv_tens2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare

theorem GlobalTheory.BadShare.conv_tens2 {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] (a a' : G → ℂ) (b b' : G' → ℂ) :
    conv (tens2 a b) (tens2 a' b') = tens2 (conv a a') (conv b b') := by sorry
