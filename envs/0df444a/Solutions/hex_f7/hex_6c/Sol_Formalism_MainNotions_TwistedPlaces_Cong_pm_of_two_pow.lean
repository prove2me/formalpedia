-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.pm_of_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:14.58701+00:00
-- url     : https://prove2.me/submissions/ef66ed5b-7dd6-4288-a550-0a8dd49fed1e

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_2c.hex_43.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_of_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong
namespace Formalism.MainNotions.TwistedPlaces.Cong
theorem _root_.solution (a : ℕ) : ∀ (K : ℕ) (x : ℤ), Odd x →
    ((2:ℤ) ^ K ∣ x ^ (2 ^ a) - 1 ∨ (2:ℤ) ^ K ∣ x ^ (2 ^ a) + 1) →
    ((2:ℤ) ^ (K - a) ∣ x - 1 ∨ (2:ℤ) ^ (K - a) ∣ x + 1) := by
  induction a with
  | zero => intro K x _ h; simpa using h
  | succ a ih =>
    intro K x hx h
    have h2 : (2:ℤ) ^ K ∣ (x ^ (2 ^ a)) ^ 2 - 1 ∨ (2:ℤ) ^ K ∣ (x ^ (2 ^ a)) ^ 2 + 1 := by
      rwa [← pow_mul, ← pow_succ]
    have := ih (K - 1) x hx (pm_of_sq K _ hx.pow h2)
    rwa [Nat.sub_sub, Nat.add_comm 1 a] at this
end Formalism.MainNotions.TwistedPlaces.Cong
