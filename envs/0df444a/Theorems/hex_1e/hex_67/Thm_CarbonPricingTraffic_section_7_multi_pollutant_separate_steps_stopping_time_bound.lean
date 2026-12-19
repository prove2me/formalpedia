-- Prove2me | Theorems.hex_1e.hex_67.Thm_CarbonPricingTraffic_section_7_multi_pollutant_separate_steps_stopping_time_bound
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_separate_steps_stopping_time_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:22:11.059485+00:00
-- url     : https://prove2.me/theorems/1e6760a5-86f3-50d8-9587-e3c20753199d
-- title:
--   Pricing with separate step sizes: the stopping rule fires within a logarithmic number of steps
-- statement:
--   **Pricing with separate step sizes: an explicit bound on when the stopping rule fires.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_pg_{j,p}x_p$ and caps are $B_j$. Pollutant $j$ has step size $\alpha w_j$, with $w_j>0$. Write
--   $$\|\lambda\|_{w^{-1}}=\Bigl(\sum_j\lambda_j^2/w_j\Bigr)^{1/2},\qquad C_w=\sum_jw_j\|g_j\|^2 .$$
--   For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$: $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Run
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j(G_j(x(\lambda^k))-B_j)\}$$
--   from $\lambda^0\ge0$. Assume:
--
--   1. $\kappa>0$ and, for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_{w^{-1}}^2$;
--   2. $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $D_0=\|\lambda^0-\lambda^*\|_{w^{-1}}^2$. For every $\varepsilon>0$ and every $n$ with
--   $$\alpha\kappa\,n\ \ge\ \log\frac{4D_0}{(1-q)^2\varepsilon^2},$$
--
--   1. $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le(1-q)\varepsilon$, so the weighted stopping rule has fired by iteration $n$; and
--   2. $\|\lambda^n-\lambda^*\|_{w^{-1}}\le\varepsilon$.
--
--   So with per-pollutant step sizes, the weighted stopping rule fires within a logarithmic number of iterations, and at that point the price is $\varepsilon$-accurate.
--
--   **Formalization Note** Norms are written as square roots of weighted sums of squares. Lean's `Real.log` returns $0$ at $0$, so the case $D_0=0$ is included.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Stopping-time bound for pricing with separate step sizes `α w_j`: in the weighted norm `‖v‖ = √(∑ v_j²/w_j)`, with `κ > 0`, `q = √(1 − α κ)` and `D_0 = ‖λ_0 − λ*‖²`, for every `ε > 0` and every `n` with `log(4 D_0 / ((1 − q)² ε²)) ≤ α κ n`, we have `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε` and `‖λ_n − λ*‖ ≤ ε`. -/
theorem section_7_multi_pollutant_separate_steps_stopping_time_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ ε > 0, ∀ n : ℕ,
      Real.log (4 * (∑ j, (lam 0 j - ls j) ^ 2 / w j) / ((1 - Real.sqrt (1 - α * κ)) ^ 2 * ε ^ 2)) ≤
          α * κ * n →
        Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ (1 - Real.sqrt (1 - α * κ)) * ε ∧
        Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ ε := by sorry

end CarbonPricingTraffic
