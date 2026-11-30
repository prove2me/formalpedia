-- Prove2me | Theorems.hex_13.hex_34.Thm_Formalism_MainNotions_TwistedPlaces_Cong_ordPM_nonempty
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.ordPM_nonempty
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:03:19.977105+00:00
-- url     : https://prove2.me/theorems/1334ea9c-4c5d-47f0-aadf-0fe7894b8ba2
-- title:
--   Cong: ord PM nonempty
-- statement:
--   The Cong construction uses the ord PM nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L450-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L450-L459

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong

theorem Formalism.MainNotions.TwistedPlaces.Cong.ordPM_nonempty (K l : ℕ) (hl : Odd l) :
    {o : ℕ | 0 < o ∧ ((l : ZMod (2 ^ K)) ^ o = 1 ∨ (l : ZMod (2 ^ K)) ^ o = -1)}.Nonempty := by sorry
