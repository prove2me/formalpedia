-- Prove2me | Theorems.hex_08.hex_21.Thm_GlobalTheory_BadShare_Indep_conj_colElt
-- name    : GlobalTheory.BadShare.Indep.conj_colElt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:42:19.841845+00:00
-- url     : https://prove2.me/theorems/08217671-5382-5228-baea-f15741fe2f4c
-- title:
--   Indep: conj col Elt
-- statement:
--   The Indep construction uses the conj col Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WhittakerTranslatesCornerLinearIndependent.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WhittakerTranslatesCornerLinearIndependent.lean#L93-L102

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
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
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.BadShare.Indep.conj_colElt (n : Fin N) (w : Fin N → ZMod g) (hw : w n = 0) (h : GG g N) (a b : Fin N) :
    (h⁻¹ * colElt n w hw * h).val a b =
      (if a = b then 1 else 0) + (∑ c, (h⁻¹).val a c * w c) * h.val n b := by sorry
