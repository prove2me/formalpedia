-- Prove2me | Theorems.hex_46.hex_b8.Thm_CarbonPricingTraffic_section_7_multi_pollutant_separate_steps_noisy_stopping_rule
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_separate_steps_noisy_stopping_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:37:29.506505+00:00
-- url     : https://prove2.me/theorems/46b8a4b7-ae25-52f7-8e08-84c156270558
-- title:
--   Noisy pricing with separate step sizes: a correct and terminating stopping rule
-- statement:
--   **Noisy multi-pollutant pricing with separate step sizes: a correct and terminating stopping rule.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_pg_{j,p}x_p$ and caps are $B_j$. Pollutant $j$ has its own step size $\alpha w_j$, with weights $w_j>0$. Prices are measured in the weighted norm
--   $$\|\lambda\|_{w^{-1}}=\Bigl(\sum_j\lambda_j^2/w_j\Bigr)^{1/2}.$$
--   For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$: $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes $o^k$ and updates
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\}.$$
--   Assume:
--
--   1. $\kappa>0$ and, for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_{w^{-1}}^2$;
--   2. $\alpha>0$, $\alpha\kappa\le1$ and $\alpha\bigl(\sum_jw_j\|g_j\|^2\bigr)^2\le\kappa\mu^2$;
--   3. the observation error is bounded in the dual weighted norm: $\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^k)))^2\bigr)^{1/2}\le V$ for all $k$.
--
--   Let $q=\sqrt{1-\alpha\kappa}\in[0,1)$ and take a threshold $\theta>2\alpha V/(1-q)$. Then:
--
--   1. **(correctness)** whenever $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le\theta$, we have
--   $$(1-q)\|\lambda^n-\lambda^*\|_{w^{-1}}\le\theta+\alpha V;$$
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le\theta$.
--
--   This is the most general form of the stopping rule in this family. Taking $w\equiv1$ recovers the noisy rule with a common step size, and taking $V=0$ recovers the exact one, up to the choice of threshold.
--
--   **Formalization Note** Norms are written as square roots of weighted sums of squares. Wardrop equilibria are taken in the sense of `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Stopping rule for noisy multi-pollutant pricing with separate step sizes `α w_j`: in the weighted norm `‖v‖ = √(∑ v_j²/w_j)`, with `κ > 0` and `q = √(1 − α κ)`, for every threshold `θ > 2 α V / (1 − q)`, (1) `‖λ_n − λ_{n+1}‖ ≤ θ` implies `(1 − q) ‖λ_n − λ*‖ ≤ θ + α V`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ θ`. -/
theorem section_7_multi_pollutant_separate_steps_noisy_stopping_rule (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
        (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ θ + α * V) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ) := by sorry

end CarbonPricingTraffic
