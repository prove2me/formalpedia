-- Prove2me | Theorems.hex_35.hex_a3.Thm_GlobalTheory_SeqCx_mem_splitSeq_iff_pairwise
-- name    : GlobalTheory.SeqCx.mem_splitSeq_iff_pairwise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:00.953133+00:00
-- url     : https://prove2.me/theorems/35a3bf47-e07c-56e3-91a0-27764caf30da
-- title:
--   Seq Cx: mem split Seq iff pairwise
-- statement:
--   The Seq Cx construction uses the mem split Seq iff pairwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedSplitSeqAndUniSeqWithMemIff.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedSplitSeqAndUniSeqWithMemIff.lean#L8-L26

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

theorem GlobalTheory.SeqCx.mem_splitSeq_iff_pairwise (R : Type) [CommRing R] (n : ℕ) (l : List ((Fin n → R) × (Fin n → R))) :
    l ∈ splitSeq R n ↔ (∀ y ∈ l, y.2 ⬝ᵥ y.1 = 1) ∧
      l.Pairwise fun y z => y.2 ⬝ᵥ z.1 = 0 ∧ z.2 ⬝ᵥ y.1 = 0 := by sorry
