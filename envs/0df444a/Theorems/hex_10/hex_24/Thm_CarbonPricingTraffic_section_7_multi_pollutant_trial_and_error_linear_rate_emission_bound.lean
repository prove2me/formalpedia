-- Prove2me | Theorems.hex_10.hex_24.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_linear_rate_emission_bound
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_linear_rate_emission_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:59:29.204339+00:00
-- url     : https://prove2.me/theorems/1024d50d-4434-531e-93a0-d173d62c006c
-- title:
--   Multi-pollutant pricing: geometric convergence of emissions
-- statement:
--   **Multi-pollutant trial-and-error pricing: geometric convergence of every pollutant's emissions.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Write $C=\sum_j\|g_j\|^2$.
--
--   Starting from $\lambda^0\ge0$, run the projected trial-and-error update
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha(G_j(x(\lambda^k))-B_j)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$.
--
--   Let $D_n=\|\lambda^n-\lambda^*\|^2$. Then for every round $n$ and every pollutant $j$,
--   $$\mu^2\bigl(G_j(x(\lambda^n))-G_j(x^*)\bigr)^2\le\|g_j\|^2\,C\,(1-\alpha\kappa)^n\,D_0 .$$
--
--   So the emissions of every pollutant converge to their equilibrium values at a geometric rate, and $|G_j(x(\lambda^n))-G_j(x^*)|$ decays like $(1-\alpha\kappa)^{n/2}$. This translates the price-space linear rate into a guarantee on the quantities the regulator monitors.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`; $\|g_j\|^2=\sum_{i,p}g_{j,p}^2$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Geometric convergence of emissions under multi-pollutant trial-and-error pricing: under the hypotheses of the linear rate, `μ² (G_j(x(λ_n)) − G_j(x*))² ≤ ‖g_j‖² C (1 − α κ)^n ‖λ_0 − λ*‖²` for every pollutant `j`. -/
theorem section_7_multi_pollutant_trial_and_error_linear_rate_emission_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n j, μ ^ 2 * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
        Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * (∑ j, ∑ ip, g j ip ^ 2) * ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2) := by sorry

end CarbonPricingTraffic
