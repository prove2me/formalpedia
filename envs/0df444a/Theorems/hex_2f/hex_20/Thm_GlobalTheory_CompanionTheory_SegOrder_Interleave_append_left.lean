-- Prove2me | Theorems.hex_2f.hex_20.Thm_GlobalTheory_CompanionTheory_SegOrder_Interleave_append_left
-- name    : GlobalTheory.CompanionTheory.SegOrder.Interleave.append_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T12:12:20.523812+00:00
-- url     : https://prove2.me/theorems/2f20b4c6-c7a1-4a86-892a-3e89e33a172a
-- title:
--   Interleave: append left
-- statement:
--   The Interleave construction uses the append left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCommonOrderedForm.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCommonOrderedForm.lean#L23-L28

import Mathlib
import Definitions.hex_97.hex_0f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_Interleave
import Definitions.hex_0f.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOrderedForm
import Definitions.hex_56.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCommonOrderedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Zc.Comb
universe u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegOrder
variable {T : Type u}

theorem GlobalTheory.CompanionTheory.SegOrder.Interleave.append_left {u v w : List T} (h : Interleave u v w) (b : List T) :
    Interleave (u ++ b) v (w ++ b) := by sorry
