-- Prove2me | Theorems.hex_41.hex_a6.Thm_ExactEmbezzlement_theorem_4_15
-- name    : ExactEmbezzlement.theorem_4_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:42.360598+00:00
-- url     : https://prove2.me/theorems/41a66c86-b556-5126-a8e5-4967c6b015f1
-- title:
--   Theorem 4.15 — the set $\Lambda_d$ of types of minimal embezzling factors
-- statement:
--   Let $d\ge2$ and let $\Lambda_d$ be the set of $\lambda\in(0,1]$ for which some state $\varphi\in\mathbb C^d\otimes\mathbb C^d$ with all Schmidt coefficients non-zero has minimal embezzling factor of type $\mathrm{III}_\lambda$. Then
--
--   1. $1\in\Lambda_d$;
--   2. for $\lambda\in(0,1)$: $\lambda\in\Lambda_d$ iff $\lambda$ is a root of some $p\in\mathbb Z[x]$ with $p(0)=-1$, $p(1)=d-1$, all non-constant coefficients non-negative, and coprime exponent list;
--   3. $\Lambda_d$ is countably infinite.
--
--   Differences from the source:
--   - generalization: statement with clauses (1), (2) → an additional conclusion (3): Λ_d is countable and infinite; reason: clause (3) is proved in the source proof (algebraic numbers are countable; p_{m,d} = x^{2m−1} + (d−1)x² − 1 gives infinitely many elements) but omitted from the statement
--   - encoding: "some Hilbert space" → Hilbert spaces in `Type` (universe 0) in the definition of Λ_d; reason: every minimal embezzling factor acts on a separable Hilbert space, which lives in Type
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Theorem 4.15, p. 28 (PDF page 28)

import Mathlib
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification

namespace ExactEmbezzlement

/-- Theorem 4.15 (arXiv:2605.22713v2, p. 28): for `d ≥ 2`, (1) `1 ∈ Λ_d`; (2) `λ ∈ (0, 1)` lies in
`Λ_d` iff `λ` is a root of some `p ∈ ℤ[x]` with `p(0) = −1`, `p(1) = d − 1`, all non-constant
coefficients non-negative and coprime exponent list; and (3) (proved in the proof)
`Λ_d` is countably infinite. -/
theorem theorem_4_15 (d : ℕ) (hd : 2 ≤ d) :
    1 ∈ Lambda d ∧
    (∀ lam ∈ Set.Ioo (0 : ℝ) 1, lam ∈ Lambda d ↔
      ∃ p : Polynomial ℤ, Polynomial.aeval lam p = 0 ∧ p.eval 0 = -1 ∧
        p.eval 1 = (d : ℤ) - 1 ∧ (∀ n, 1 ≤ n → 0 ≤ p.coeff n) ∧ ExponentListCoprime p) ∧
    (Lambda d).Countable ∧ (Lambda d).Infinite := by sorry

end ExactEmbezzlement
