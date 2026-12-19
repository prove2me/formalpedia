-- Prove2me | Theorems.hex_10.hex_3b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:49:43.389886+00:00
-- url     : https://prove2.me/theorems/103bf757-2790-50fd-a990-f36de09658c8
-- title:
--   Trial-and-error price discovery in multi-pollutant credit markets
-- statement:
--   This result shows that independent trial-and-error price adjustment finds the market equilibrium of tradable credit schemes for several pollutants at once, without any knowledge of the travel-time functions.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$):
--   $$\mu\|x-y\|^2\le\langle\tau(x)-\tau(y),x-y\rangle.$$
--   For each pollutant $j\in J$ let $g_j\in\mathbb R^P$ be constant emission factors with total emissions $G_j(x)=\sum_pg_{j,p}x_p$, and let $B_j$ credits be issued. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. As in Section 5.3, $(x^*,\lambda^*)$ is a market equilibrium if $\lambda^*\ge0$, $x^*\in\mathrm{WE}(\lambda^*)$, $G_j(x^*)\le B_j$ and $\lambda^*_j\,(B_j-G_j(x^*))=0$ for all $j$.
--
--   Starting from any $\lambda_0\ge0$, each credit price is adjusted from its own observed emissions:
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha\big(G_j(x(\lambda_k))-B_j\big)\Big).$$
--   Let $C=\sum_j\|g_j\|^2$. Then, for every market equilibrium $(x^*,\lambda^*)$:
--
--   1. **Fejér monotonicity.** For every $k$,
--   $$\|\lambda_{k+1}-\lambda^*\|^2\le\|\lambda_k-\lambda^*\|^2-\alpha\,(2\mu-\alpha C)\,\|x(\lambda_k)-x^*\|^2.$$
--   2. **Convergence of flows.** If $\alpha C<2\mu$, then $\|x(\lambda_k)-x^*\|^2\to0$: the realized flows converge to the market-clearing flow.
--
--   With several pollutants there is in general no least implementing price vector, and raising one price can increase another pollutant's emissions. Even so, the simple decentralized rule never moves away from any market-clearing price vector, and it drives traffic to the market-clearing flow. No potential function is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 5.3, pp. 33-34 (tradable credit schemes, market equilibrium); Section 7 (Conclusion), p. 40 (robust pricing rules)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Price discovery in multi-pollutant credit markets by trial and error** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3,
pp. 33–34: a flow–price pair `(x, λ)` is a market equilibrium of a tradable credit scheme `(B, g)` if
`x ∈ WE(λ)`, `G(x) ≤ B` and `λ (G(x) − B) = 0`; Section 7, p. 40, robust pricing rules). Several
pollutants `j ∈ J` with constant factors `g_j`, one credit market per pollutant with `B_j` credits.
Let `τ` be `μ`-strongly monotone on the feasible set (`μ > 0`), `xs l ∈ WE(τ + ∑_j l_j g_j)` for
`l ≥ 0`, and `(x*, λ*)` any market equilibrium: `λ* ≥ 0`, `x* ∈ WE(λ*)`, `G_j(x*) ≤ B_j` and
`λ*_j (B_j − G_j(x*)) = 0`. The regulator adjusts every price from observed emissions,
`λ_{k+1,j} = max(0, λ_{k,j} + α (G_j(x(λ_k)) − B_j))`, from any `λ₀ ≥ 0`. With
`C = ∑_j ‖g_j‖²`:
1. (Fejér monotonicity) `‖λ_{k+1} − λ*‖² ≤ ‖λ_k − λ*‖² − α (2μ − α C) ‖x(λ_k) − x*‖²`;
2. if `α C < 2μ`, the flows converge to the market-clearing flow: `‖x(λ_k) − x*‖² → 0`. -/
theorem section_7_multi_pollutant_trial_and_error (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 -
      α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ →
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
