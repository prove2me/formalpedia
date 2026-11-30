-- Prove2me | Theorems.hex_2c.hex_b3.Thm_GlobalTheory_TorsionForm_OneVec_card_of_ne_small
-- name    : GlobalTheory.TorsionForm.OneVec.card_of_ne_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:09:59.406354+00:00
-- url     : https://prove2.me/theorems/2cb383cc-0ef2-5c7f-a971-0a1feca84ad5
-- title:
--   One Vec: card of ne small
-- statement:
--   The One Vec construction uses the card of ne small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PhiPullBaseComm.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PhiPullBaseComm.lean#L20-L25

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec

theorem GlobalTheory.TorsionForm.OneVec.card_of_ne_small (S : Finset (Fin (1 + 1))) (h0 : ¬ S = ∅)
    (h1 : ¬ S = {Fin.castAdd 1 (0 : Fin 1)}) (h2 : ¬ S = {Fin.natAdd 1 (0 : Fin 1)}) :
    S.card = 2 := by sorry
