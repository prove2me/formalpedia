-- Prove2me | Theorems.hex_3d.hex_5b.Thm_CarbonPricingTraffic_theorem_5_3_upper_end_infinite
-- name    : CarbonPricingTraffic.theorem_5_3_upper_end_infinite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:28:42.104801+00:00
-- url     : https://prove2.me/theorems/3d5bbfc7-373c-51bc-8d52-0c8d923fc5f9
-- title:
--   Theorem 5.3 (proof): $\overline\lambda=\infty$ iff $B=B_{\min}$
-- statement:
--   Let $WE(\lambda)$ be the set of Wardrop equilibria at price $\lambda$, let $G$ be the total externality, and assume $WE(\lambda)\ne\emptyset$ for every $\lambda\ge0$. Let $B_{\min}$ be the minimum feasible budget, and suppose there is a threshold $\lambda_{\mathrm{thr}}$ such that
--   $$
--   G(x)=B_{\min}\qquad\text{for all }x\in WE(\lambda),\ \lambda\ge\lambda_{\mathrm{thr}}
--   $$
--   (Corollary 3.1 provides such a threshold). Let $B\ge B_{\min}$ be a budget. Then
--   $$
--   L([B,\infty))=\{\lambda\ge0\mid\exists x\in WE(\lambda):G(x)\ge B\}\ \text{is unbounded}\iff B=B_{\min}.
--   $$
--
--   The upper end of the interval of market equilibrium prices in Lemma 5.6 is $\overline\lambda=\sup\bigl(L([B,\infty))\cup\{0\}\bigr)$. So this is the statement "the upper bound $\overline\lambda$ is infinite if and only if $B=B_{\min}$" from the proof of Theorem 5.3. It is the test the algorithm performs before running the second binary search.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.3, p. 35

import Mathlib

namespace CarbonPricingTraffic

/-- **`λ̄ = ∞` iff `B = B_min`, in the proof of Theorem 5.3** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 35). Let `WE(λ) ≠ ∅` for all
`λ ≥ 0`, and let `λ_thr` be a threshold beyond which every equilibrium attains the minimum feasible
budget: `G(x) = B_min` for all `x ∈ WE(λ)`, `λ ≥ λ_thr` (Corollary 3.1). For a feasible budget
`B ≥ B_min`, the set `L([B,∞)) = {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≥ B}` is unbounded (i.e. the upper end
`λ̄` of the market-price interval is infinite) if and only if `B = B_min`. -/
theorem theorem_5_3_upper_end_infinite {X : Type} (WE : ℝ → Set X) (G : X → ℝ)
    (B Bmin lthr : ℝ) (hne : ∀ l, 0 ≤ l → (WE l).Nonempty)
    (hthr : ∀ l, lthr ≤ l → ∀ x ∈ WE l, G x = Bmin) (hB : Bmin ≤ B) :
    ¬ BddAbove {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ↔ B = Bmin := by sorry

end CarbonPricingTraffic
