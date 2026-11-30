-- Prove2me | Theorems.hex_43.hex_fd.Thm_GlobalTheory_StrictInterlace_alt_block_lower
-- name    : GlobalTheory.StrictInterlace.alt_block_lower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:11:54.591646+00:00
-- url     : https://prove2.me/theorems/43fd03c4-c9bb-5005-b284-f891c9b1d9db
-- title:
--   Strict Interlace: alt block lower
-- statement:
--   The Strict Interlace construction uses the alt block lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StrictInterlaceGanGrossPrasadBigSmall.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StrictInterlaceGanGrossPrasadBigSmall.lean#L66-L75

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_8e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open GlobalTheory GlobalTheory.StrictInterlace

theorem GlobalTheory.StrictInterlace.alt_block_lower (n : ℕ) : ∀ c : ℚ, Alt (c + n / 2) (block c n) (block (c - 1 / 2) n) (c - n / 2) := by sorry
