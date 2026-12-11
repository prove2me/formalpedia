-- Prove2me | Theorems.hex_13.hex_db.Thm_Molnar2026SmithRandomBallot_condorcet_consistent_not_strategyproof
-- name    : Molnar2026SmithRandomBallot.condorcet_consistent_not_strategyproof
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:46:27.996555+00:00
-- url     : https://prove2.me/theorems/13db9c70-952d-51c7-8830-52292ffe7c59
-- title:
--   Proposition 6.1: no Condorcet-consistent rule is strategy-proof
-- statement:
--   For any odd n >= 3 and three distinct candidates, no lottery-valued rule that elects a Condorcet winner with probability one is strategy-proof (some voter with some utility representing her ranking gains by misreporting).
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Proposition 6.1

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem condorcet_consistent_not_strategyproof {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (F : Finset α → Profile α n → α → ℚ)
    (hF : ∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R →
      IsLottery A (F A R))
    (hcond : ∀ (A : Finset α) (R : Profile α n) (x : α), IsProfileOn A R →
      IsCondorcetWinner R A x → F A R x = 1) :
    ¬ ∀ (A : Finset α) (R R' : Profile α n) (i : Fin n), IsProfileOn A R → IsProfileOn A R' →
      (∀ j, j ≠ i → R' j = R j) → ∀ u : α → ℚ, Represents (R i) u →
      expUtil A u (F A R') ≤ expUtil A u (F A R) := by sorry

end Molnar2026SmithRandomBallot
