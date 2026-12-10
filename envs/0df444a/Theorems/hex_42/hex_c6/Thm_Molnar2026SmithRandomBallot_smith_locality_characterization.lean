-- Prove2me | Theorems.hex_42.hex_c6.Thm_Molnar2026SmithRandomBallot_smith_locality_characterization
-- name    : Molnar2026SmithRandomBallot.smith_locality_characterization
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:45:49.329889+00:00
-- url     : https://prove2.me/theorems/42c65577-2978-5df3-9221-6aa553138b75
-- title:
--   Corollary A.11: SRB is the unique Smith-efficient rule with anonymity, clone contraction, Smith-preserving locality
-- statement:
--   Fix an odd n >= 3 and an infinite universe. A lottery-valued family F is Smith-efficient, anonymous, satisfies subordinate-clone contraction and locality whenever the swap keeps the Smith set, if and only if F is the Smith Random Ballot.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix A, Corollary A.11

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem smith_locality_characterization {α : Type*} [DecidableEq α] [Infinite α] (n : ℕ) (hn : Odd n)
    (h3 : 3 ≤ n) (F : Finset α → Profile α n → α → ℚ)
    (hF : ∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R →
      IsLottery A (F A R)) :
    ((∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R →
        ∀ x, x ∉ smith R A → F A R x = 0) ∧
      (∀ (A : Finset α) (R : Profile α n) (σ : Equiv.Perm (Fin n)), A.Nonempty →
        IsProfileOn A R → F A (R ∘ σ) = F A R) ∧
      (∀ (A : Finset α) (R : Profile α n) (c d : α), A.Nonempty → IsProfileOn A R → c ∈ A →
        d ∈ A → IsSubordinateClone R c d → F A R = F (A.erase d) (restrict R (A.erase d))) ∧
      (∀ (A : Finset α) (R R' : Profile α n) (a b : α), A.Nonempty → IsProfileOn A R →
        IsProfileOn A R' → SwapOnOneBallot R R' a b → smith R' A = smith R A →
        ∀ z ∈ A, z ≠ a → z ≠ b → F A R' z = F A R z)) ↔
    ∀ (A : Finset α) (R : Profile α n), A.Nonempty → IsProfileOn A R → F A R = srb R A := by sorry

end Molnar2026SmithRandomBallot
