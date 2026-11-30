-- Prove2me | Theorems.hex_2c.hex_43.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_of_sq
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.pm_of_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:09.709266+00:00
-- url     : https://prove2.me/theorems/2c43e7b6-076d-4b66-9ff9-18ed015cadec
-- title:
--   Cong: pm of sq
-- statement:
--   The Cong construction uses the pm of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L393-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L393-L424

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

theorem Formalism.MainNotions.TwistedPlaces.Cong.pm_of_sq (K : ℕ) (y : ℤ) (hy : Odd y)
    (h : (2:ℤ) ^ K ∣ y ^ 2 - 1 ∨ (2:ℤ) ^ K ∣ y ^ 2 + 1) :
    (2:ℤ) ^ (K - 1) ∣ y - 1 ∨ (2:ℤ) ^ (K - 1) ∣ y + 1 := by sorry
