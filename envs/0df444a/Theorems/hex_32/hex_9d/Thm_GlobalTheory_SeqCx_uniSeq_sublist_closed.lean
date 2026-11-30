-- Prove2me | Theorems.hex_32.hex_9d.Thm_GlobalTheory_SeqCx_uniSeq_sublist_closed
-- name    : GlobalTheory.SeqCx.uniSeq_sublist_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:02.233361+00:00
-- url     : https://prove2.me/theorems/329d987f-8ff7-538f-9beb-663676ead54b
-- title:
--   Seq Cx: uni Seq sublist closed
-- statement:
--   The Seq Cx construction uses the uni Seq sublist closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedSplitSeqAndUniSeqWithMemIff.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedSplitSeqAndUniSeqWithMemIff.lean#L52-L57

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedSplitSeqAndUniSeqWithMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCx

theorem GlobalTheory.SeqCx.uniSeq_sublist_closed (R : Type) [CommRing R] (n : ℕ) : SubClosed (uniSeq R n) := by sorry
