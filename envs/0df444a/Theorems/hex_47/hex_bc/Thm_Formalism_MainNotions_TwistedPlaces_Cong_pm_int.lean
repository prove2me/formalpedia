-- Prove2me | Theorems.hex_47.hex_bc.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_int
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.pm_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:16.844895+00:00
-- url     : https://prove2.me/theorems/47bc7b7c-dbeb-4a09-91e2-d8cdd5248fc1
-- title:
--   Cong: pm int
-- statement:
--   The Cong construction uses the pm int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L438-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L438-L448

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

theorem Formalism.MainNotions.TwistedPlaces.Cong.pm_int (K : ℕ) (x : ℤ) (hx : Odd x) (o : ℕ) (ho : 0 < o)
    (h : (2:ℤ) ^ K ∣ x ^ o - 1 ∨ (2:ℤ) ^ K ∣ x ^ o + 1) :
    (2:ℤ) ^ (K - padicValNat 2 o) ∣ x - 1 ∨ (2:ℤ) ^ (K - padicValNat 2 o) ∣ x + 1 := by sorry
