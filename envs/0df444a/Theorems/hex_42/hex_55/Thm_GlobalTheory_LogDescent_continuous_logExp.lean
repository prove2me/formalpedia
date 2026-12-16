-- Prove2me | Theorems.hex_42.hex_55.Thm_GlobalTheory_LogDescent_continuous_logExp
-- name    : GlobalTheory.LogDescent.continuous_logExp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:08.031481+00:00
-- url     : https://prove2.me/theorems/42551d64-1fbd-5153-9195-1db65651bad2
-- title:
--   Log Descent: continuous log Exp
-- statement:
--   The Log Descent construction uses the continuous log Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicDescentPunctPolydiscLogCover.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicDescentPunctPolydiscLogCover.lean#L11-L16

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bb.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicDescentPunctPolydiscLogCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDescent
open Complex Topology

theorem GlobalTheory.LogDescent.continuous_logExp (n a : ℕ) : Continuous (logExp a : (Fin n → ℂ) → Fin n → ℂ) := by sorry
