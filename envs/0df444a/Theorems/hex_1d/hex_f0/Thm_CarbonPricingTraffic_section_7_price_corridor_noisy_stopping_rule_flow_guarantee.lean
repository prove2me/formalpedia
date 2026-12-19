-- Prove2me | Theorems.hex_1d.hex_f0.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_stopping_rule_flow_guarantee
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_stopping_rule_flow_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:46:07.811483+00:00
-- url     : https://prove2.me/theorems/1df0ac77-141c-59d2-8479-8d43bbb673a5
-- title:
--   Noisy corridor pricing: the stopping rule certifies the flow
-- statement:
--   **Noisy corridor pricing: the stopping rule certifies the traffic flow.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$. Write $C=\sum_j\|g_j\|^2$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Assume $\kappa>0$ and, for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2 .$$
--   Assume also $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$. Starting from $\lambda^0\ge0$, the regulator observes $o^k$ with $\|o^k-G(x(\lambda^k))\|\le V$ and updates
--   $$\lambda^{k+1}_j=\min\bigl\{h_j,\ \max\{\ell_j,\ \lambda^k_j+\alpha(o^k_j-B_j)\}\bigr\}.$$
--   Let $q=\sqrt{1-\alpha\kappa}$ and take a threshold $\theta>2\alpha V/(1-q)$. Then:
--
--   1. **(flow guarantee)** whenever $\|\lambda^n-\lambda^{n+1}\|\le\theta$, we have
--   $$(1-q)\,\mu\,\|x(\lambda^n)-x^*\|\le\sqrt C\,(\theta+\alpha V);$$
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|\le\theta$.
--
--   So for an emission trading system with a price corridor and noisy emission measurements, the update-size stopping rule certifies that the traffic pattern is close to the corridor-equilibrium flow.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Flow guarantee of the noisy corridor stopping rule: under the hypotheses of the noisy corridor linear rate with `κ > 0`, `q = √(1 − α κ)` and `C = ∑_j ‖g_j‖²`, for every threshold `θ > 2 α V / (1 − q)`, (1) `‖λ_n − λ_{n+1}‖ ≤ θ` implies `(1 − q) μ ‖x(λ_n) − x*‖ ≤ √C (θ + α V)`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ θ`. -/
theorem section_7_price_corridor_noisy_stopping_rule_flow_guarantee (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ θ > 2 * α * V / (1 - Real.sqrt (1 - α * κ)),
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ →
        (1 - Real.sqrt (1 - α * κ)) * (μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2)) ≤
          Real.sqrt (∑ j, ∑ ip, g j ip ^ 2) * (θ + α * V)) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ) := by sorry

end CarbonPricingTraffic
