-- Prove2me | Theorems.hex_32.hex_d2.Thm_EqualPay_lemma_4_8
-- name    : EqualPay.lemma_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:54.125632+00:00
-- url     : https://prove2.me/theorems/32d24b7c-e116-5a11-b40f-80226896cbb0
-- title:
--   Lemma 4.8 (corrected: Σα ≤ 1) — an unaligned contract induces reward at most 2ℓ³
-- statement:
--   For every integer $\ell\ge5$, $G$ with $|G|=\ell^2$, every contract $\alpha$ with $\sum_i\alpha_i\le1$ that is not aligned with respect to $G$, and every $S\in NE(\alpha)$ on the unscaled $I^{(G)}$: $f^{(G)}(S)\le2\ell^3$.
--
--   Differences from the source:
--   - correction: any contract unaligned w.r.t. G (Definition 4.7, which counts every contract with Σα > 1 as unaligned) → contracts with Σ_i α_i ≤ 1 that are unaligned; reason: false for Σα > 1: with α ≡ 1, the profile in which every agent takes exactly one action is an equilibrium (dropping it loses 1 > 1/(2ℓ^3), adding actions gains nothing) with f = ℓ^7 > 2ℓ^3; the proof uses 'the assumption that Σ α_i ≤ 1'. Excluded: contracts with Σα > 1, whose profit is ≤ 0, so Lemma 4.10 and Theorems 4.2, B.8 are unaffected
--   - encoding: the instances I^(G), I' scaled by 1/ℓ^7 so that f ∈ [0,1] (p. 17) → the unscaled instances (f up to ℓ^7, costs 1/(2ℓ^3)); reason: the lemma's quantities (demand sets at the given prices, equilibria, ratios, the bounds ℓ^4/2 and 2ℓ^3) are those the paper computes unscaled
--   - encoding: agents 1..ℓ^7, T_i = {(i−1)ℓ^3+1, …, iℓ^3} → 0-based: action j ∈ Fin ℓ^10 belongs to agent ⌊j/ℓ^3⌋ ∈ Fin ℓ^7; reason: relabelling
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 4.8, p. 19

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_d9.hex_b6.Def_EqualPay_HardXOS

set_option autoImplicit false

namespace EqualPay

/-- **Lemma 4.8** (Upper Bound for Unaligned Contracts; arXiv:2601.15478v2, p. 19), corrected. Let `|G| = ℓ^2`. For
any contract `α` with `Σ_i α_i ≤ 1` that is unaligned with respect to `G` and any equilibrium `S`,
`f(S) ≤ 2ℓ^3`.

**Formalization Note** (declared correction) As printed the lemma covers every unaligned contract, including those
with `Σα > 1`, for which it is false (with `α ≡ 1`, every agent taking exactly one action is an equilibrium with
`f = ℓ^7 > 2ℓ^3`); the proof uses "the assumption that `Σ_{i ∈ A} α_i ≤ 1`", which is added. On the unscaled
`I^(G)`, `ℓ ≥ 5`. -/
theorem lemma_4_8 (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (G : Finset (Fin (ℓ ^ 7))) (hG : G.card = ℓ ^ 2)
    (α : Fin (ℓ ^ 7) → ℝ) (hα : IsContract α) (hsum : ∑ i, α i ≤ 1) (hun : ¬ HardXOS.IsAligned ℓ α G)
    (S : Finset (Fin (ℓ ^ 10))) (hS : (HardXOS.inst ℓ G).IsNE α S) :
    (HardXOS.inst ℓ G).f S ≤ 2 * (ℓ : ℝ) ^ 3 := by sorry

end EqualPay
