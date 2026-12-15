-- Prove2me | Theorems.hex_0f.hex_6c.Thm_ElliottHalberstam_psiMod_eq_sum_characters
-- name    : ElliottHalberstam.psiMod_eq_sum_characters
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:19.256142+00:00
-- url     : https://prove2.me/theorems/0f6ce2a5-ce17-578f-8556-8eac005e510d
-- title:
--   ψ(x; q, a) = (1/φ(q)) ∑_χ χ̄(a) ψ(x, χ) for a coprime to q
-- statement:
--   `ψ(x; q, a) = (1/φ(q)) ∑_χ χ̄(a) ψ(x, χ)` for `a` coprime to `q`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterExpansion.lean#L42-L48

import Mathlib
import Definitions.hex_56.hex_e8.Def_EH_BasicMore
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.psiMod_eq_sum_characters {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (psiMod x q a : ℂ) =
      (∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ) / q.totient := by sorry
