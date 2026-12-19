-- Prove2me | Theorems.hex_0e.hex_5f.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_separate_steps
-- name    : CarbonPricingTraffic.section_7_price_corridor_trial_and_error_separate_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:18:18.340481+00:00
-- url     : https://prove2.me/theorems/0e5f5c71-0bfb-5ff4-9b15-a55d6c2a26d9
-- title:
--   Trial-and-error pricing with a price corridor and per-pollutant steps
-- statement:
--   This result allows each pollutant's credit price to be adjusted with its own step size in trial-and-error pricing with price floors and ceilings.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Fix per-pollutant steps $\alpha_j>0$. Start from any $\lambda^0\ge0$ and run the clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   Write $C_\alpha=\sum_j\alpha_j\|g_j\|^2$. Then:
--
--   1. A weighted price error decreases at every step:
--   $$\sum_j\frac{(\lambda^{k+1}_j-\lambda^*_j)^2}{\alpha_j}\ \le\ \sum_j\frac{(\lambda^k_j-\lambda^*_j)^2}{\alpha_j}-(2\mu-C_\alpha)\,\|x(\lambda^k)-x^*\|^2 .$$
--   2. If $C_\alpha<2\mu$, the equilibrium flows converge to the corridor-equilibrium flow: $\|x(\lambda^k)-x^*\|\to0$.
--
--   Pollutants whose emissions react weakly to prices can thus be given larger steps without slowing down the others.
--
--   **Formalization Note.** Emissions are `Inst.totalExt (Inst.constExt g) j`, and convergence is stated as `Filter.Tendsto … atTop (nhds 0)` for the squared flow error.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Clamped (price-corridor) trial-and-error pricing with per-pollutant steps `α_j`: the weighted price error `Σ (λ_j − λ*_j)²/α_j` drops by `(2μ − Σ α_j‖g_j‖²) ‖x_k − x*‖²`, and the flows converge when `Σ α_j‖g_j‖² < 2μ`. -/
theorem section_7_price_corridor_trial_and_error_separate_steps (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : J → ℝ) (hα : ∀ j, 0 < α j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 / α j ≤ ∑ j, (lam k j - ls j) ^ 2 / α j -
      (2 * μ - ∑ j, α j * ∑ ip, g j ip ^ 2) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ →
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
