-- Prove2me | Theorems.hex_41.hex_40.Thm_CarbonPricingTraffic_section_7_multi_pollutant_separate_steps_noisy_stopping_rule_flow_guarantee
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_separate_steps_noisy_stopping_rule_flow_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:54:32.591359+00:00
-- url     : https://prove2.me/theorems/41403330-aa84-5b03-b750-2e710c0e3432
-- title:
--   Noisy pricing with separate step sizes: the stopping rule certifies the flow
-- statement:
--   **Noisy pricing with separate step sizes: the stopping rule certifies the traffic flow.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_pg_{j,p}x_p$ and caps are $B_j$. Pollutant $j$ has step size $\alpha w_j$, with $w_j>0$. Write
--   $$\|\lambda\|_{w^{-1}}=\Bigl(\sum_j\lambda_j^2/w_j\Bigr)^{1/2},\qquad C_w=\sum_jw_j\|g_j\|^2 .$$
--   For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$: $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes $o^k$ with $\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^k)))^2\bigr)^{1/2}\le V$ and updates
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\}.$$
--   Assume:
--
--   1. $\kappa>0$ and, for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_{w^{-1}}^2$;
--   2. $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and take a threshold $\theta>2\alpha V/(1-q)$. Then:
--
--   1. **(flow guarantee)** whenever $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le\theta$, we have
--   $$(1-q)\,\mu\,\|x(\lambda^n)-x^*\|\le\sqrt{C_w}\,(\theta+\alpha V);$$
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le\theta$.
--
--   So the flow-level guarantee of the stopping rule holds for per-pollutant step sizes, provided the weighted constant $C_w$ replaces $C$.
--
--   **Formalization Note** Norms are written as square roots of (weighted) sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Flow guarantee of the weighted noisy stopping rule: with steps `α w_j`, the weighted norm `‖v‖ = √(∑ v_j²/w_j)`, `κ > 0`, `q = √(1 − α κ)` and `C_w = ∑_j w_j ‖g_j‖²`, for every threshold `θ > 2 α V / (1 − q)`, (1) `‖λ_n − λ_{n+1}‖ ≤ θ` implies `(1 − q) μ ‖x(λ_n) − x*‖ ≤ √C_w (θ + α V)`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ θ`. -/
theorem section_7_multi_pollutant_separate_steps_noisy_stopping_rule_flow_guarantee (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ θ > 2 * α * V / (1 - Real.sqrt (1 - α * κ)),
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ →
        (1 - Real.sqrt (1 - α * κ)) * (μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2)) ≤
          Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * (θ + α * V)) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ) := by sorry

end CarbonPricingTraffic
