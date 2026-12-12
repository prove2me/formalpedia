-- Prove2me | Theorems.hex_03.hex_13.Thm_Molnar2026SmithRandomBallot_lemA3
-- name    : Molnar2026SmithRandomBallot.lemA3
-- status  : Proved
-- author  : @entmoot
-- created : 2026-12-12T03:33:38.942719+00:00
-- url     : https://prove2.me/theorems/03130b94-d345-5391-9dd6-8888764532a8
-- title:
--   Lemma A.3: differences under two adjacent transpositions
-- statement:
--   Let $\mathcal{A}$ be a finite nonempty agenda of candidates and let $G$ assign to each full-Smith profile $R$ on $A$ a lottery $G_A(R)$. Assume $G$ is locality-respecting: if two full-Smith profiles $R, R'$ on $A$ differ by interchanging adjacent candidates $a, b$ on one ballot, then $G_A(R')(z) = G_A(R)(z)$ for every $z \in A \setminus \{a, b\}$.
--
--   Let $R, R', P, P'$ be full-Smith profiles on $A$ such that $R'$ arises from $R$ by interchanging $a, b$ on one voter's ballot, $P$ arises from $R$ by interchanging $c, d$ on one voter's ballot, $P'$ arises from $R'$ by the same interchange of $c, d$, $P'$ arises from $P$ by interchanging $a, b$, and $\{c, d\} \neq \{a, b\}$. Then, for every candidate $z$,
--
--   $$G_A(R')(z) - G_A(R)(z) = G_A(P')(z) - G_A(P)(z).$$
--
--   The condition that $P'$ arises from $P$ by interchanging $a, b$ holds in the setting of the paper, where the second transposition is on another voter's ballot. It is stated as a hypothesis here because the Lean statement uses it directly.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix A.1, Lemma A.3.

import Mathlib
import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem lemA3 {n : ℕ} (G : Finset α → Profile α n → α → ℚ) (A : Finset α)
    (hLot : ∀ R : Profile α n, IsProfileOn A R → IsFullSmith R A → IsLottery A (G A R))
    (hLoc : ∀ (R R' : Profile α n) (a b : α), IsProfileOn A R → IsProfileOn A R' →
      IsFullSmith R A → IsFullSmith R' A → SwapOnOneBallot R R' a b →
      ∀ z ∈ A, z ≠ a → z ≠ b → G A R' z = G A R z)
    (R R' P P' : Profile α n) (a b c d : α) (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A)
    (hR : IsProfileOn A R) (hR' : IsProfileOn A R') (hP : IsProfileOn A P)
    (hP' : IsProfileOn A P')
    (hFR : IsFullSmith R A) (hFR' : IsFullSmith R' A) (hFP : IsFullSmith P A)
    (hFP' : IsFullSmith P' A)
    (h1 : SwapOnOneBallot R R' a b) (h2 : SwapOnOneBallot R P c d)
    (h3 : SwapOnOneBallot R' P' c d) (h4 : SwapOnOneBallot P P' a b)
    (hcd : ({c, d} : Finset α) ≠ {a, b}) :
    ∀ z, G A R' z - G A R z = G A P' z - G A P z := by sorry

end Molnar2026SmithRandomBallot
