-- Prove2me | Theorems.hex_11.hex_48.Thm_P2M_GlobalTheory_multiset_le_list_sum__c92a5733aa9f
-- name    : P2M_GlobalTheory_multiset_le_list_sum__c92a5733aa9f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:01.246985+00:00
-- url     : https://prove2.me/theorems/1148dc66-93d5-45b2-a34f-d7da6ff4e6df
-- title:
--   P2 M Global Theory multiset le list sum  c92a5733aa9f: P2 M Global Theory multiset le list sum  c92a5733aa9f
-- statement:
--   The P2 M Global Theory multiset le list sum  c92a5733aa9f construction uses the P2 M Global Theory multiset le list sum  c92a5733aa9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SegmentEigenvalueSumFormula.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SegmentEigenvalueSumFormula.lean#L11-L19

import Mathlib
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem P2M_GlobalTheory_multiset_le_list_sum__c92a5733aa9f {α : Type*} (l : List (Multiset α)) (m : Multiset α) (h : m ∈ l) :
    m ≤ l.sum := by sorry

alias «GlobalTheory».«multiset_le_list_sum'» := P2M_GlobalTheory_multiset_le_list_sum__c92a5733aa9f
