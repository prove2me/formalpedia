-- Prove2me | Theorems.hex_0e.hex_b2.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_pullOp_single
-- name    : GlobalTheory.TorsionForm.OneVec.StrPull.pullOp_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:09:32.246507+00:00
-- url     : https://prove2.me/theorems/0eb208f8-39c9-5932-8639-d03a76d457bc
-- title:
--   Str Pull: pull Op single
-- statement:
--   The Str Pull construction uses the pull Op single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L82-L91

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

theorem GlobalTheory.TorsionForm.OneVec.StrPull.pullOp_single {n g : ℕ} (a : Fin n → ℂ) (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g))
    (I : Finset (Fin g)) :
    pullOp a K (Pi.single (join ∅ I) 1) = pullFull a (K (Pi.single (join ∅ I) 1)) := by sorry
