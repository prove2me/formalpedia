-- Prove2me | Theorems.hex_1f.hex_5f.Thm_CarbonPricingTraffic_theorem_5_1_lambda_max
-- name    : CarbonPricingTraffic.theorem_5_1_lambda_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:32:22.259808+00:00
-- url     : https://prove2.me/theorems/1f5fbec8-ea7e-53fa-81f8-b8f0fa52f341
-- title:
--   Theorem 5.1 (proof): above $\lambda_{\max}=Q\sum_e\tau_e(D)+1$ equilibria minimise the externality
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times $\tau_e$, demands $d_i$ with total $D=\sum_i d_i$, and constant externality factors $g_e\ge0$ with total externality $G(x)=\sum_e g_ex_e$. Let $Q\ge1$ be a natural number such that $Qg_e\in\mathbb Z$ for every edge $e$, for instance the product of the denominators of the rational $g_e$. Then for every price
--
--   $$\lambda>Q\sum_{e\in E}\tau_e(D)$$
--
--   every equilibrium $x\in WE(\lambda)$ satisfies $G(x)\le G(y)$ for all feasible flows $y$.
--
--   In the proof of Theorem 5.1 this justifies the choice $\lambda_{\max}=Q\sum_e\tau_e(D)+1$: beyond $\lambda_{\max}$, only paths of minimal externality carry flow, and the equilibrium curve can be continued constantly to $+\infty$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1 (p. 30), definition of λ_max; Corollary 3.1 (p. 13)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Theorem 5.1, the price `λ_max`** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 30: "Let `λ_max := Q · ∑_e τ_e(D) + 1`
… where `Q` is the product of the denominators of all `g_e`. Then … for `λ ≥ λ_max` only paths with
minimal externality are used in an equilibrium"). Let `Q ≥ 1` be a natural number with `Q g_e ∈ ℤ`
for every edge (e.g. the product of the denominators of the `g_e`), and `D = ∑_i d_i`. For every
price `λ > Q ∑_e τ_e(D)`, every equilibrium `x ∈ WE(λ)` has the minimum total externality among all
feasible flows. -/
theorem theorem_5_1_lambda_max (N : PANetwork) (hN : N.WellFormed) (Q : ℕ) (hQ : 0 < Q)
    (hint : ∀ e, ∃ n : ℤ, (Q : ℝ) * N.ext e = n) (t : ℝ)
    (ht : (Q : ℝ) * ∑ e, N.travelCost e (∑ i, N.dem i) < t) (x : N.PFlow) (hx : x ∈ N.WEq hN t)
    (y : N.PFlow) (hy : y ∈ (N.toInst hN).feasible) : N.Gx x ≤ N.Gx y := by sorry

end CarbonPricingTraffic
