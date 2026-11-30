-- Prove2me | Theorems.hex_47.hex_0a.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_mem_join_natAdd
-- name    : GlobalTheory.TorsionForm.OneVec.StrPull.mem_join_natAdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:07:46.409599+00:00
-- url     : https://prove2.me/theorems/470a8758-a299-5907-a53c-a4ed0180a767
-- title:
--   Str Pull: mem join nat Add
-- statement:
--   The Str Pull construction uses the mem join nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L24-L35

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.StrPull

theorem GlobalTheory.TorsionForm.OneVec.StrPull.mem_join_natAdd {m g : ℕ} (S : Finset (Fin m)) (I : Finset (Fin g)) (c : Fin g) :
    Fin.natAdd m c ∈ join S I ↔ c ∈ I := by sorry
