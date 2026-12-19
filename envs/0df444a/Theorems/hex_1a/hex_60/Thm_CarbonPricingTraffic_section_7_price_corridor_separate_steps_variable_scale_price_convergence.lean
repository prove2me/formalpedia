-- Prove2me | Theorems.hex_1a.hex_60.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_variable_scale_price_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_variable_scale_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:13:24.179622+00:00
-- url     : https://prove2.me/theorems/1a60362b-2472-5905-b383-2cbdbe7a1261
-- title:
--   Corridor pricing with separate step weights and diminishing scale: price convergence
-- statement:
--   This result shows that trial-and-error pricing inside a price corridor, with a separate step weight for each credit market and a diminishing common step scale, converges to corridor-equilibrium prices. Price corridors are the price floors and ceilings of an emission trading system such as ETS-II.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Fix weights $w_j>0$ and scales $\alpha_k>0$ with $\alpha_k\sum_jw_j\|g_j\|^2\le\mu$ for all $k$, and assume $\sum_k\alpha_k=\infty$. Start from any $\lambda^0\ge0$ and update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_kw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   Then there is a price vector $\bar\lambda$ with
--   $$\lambda^k\longrightarrow\bar\lambda\qquad(k\to\infty),$$
--   and $(\bar\lambda,x^*)$ is again a corridor equilibrium: $\ell_j\le\bar\lambda_j\le h_j$, $x^*\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $\bar\lambda_j>\ell_j\Rightarrow G_j(x^*)\ge B_j$, and $\bar\lambda_j<h_j\Rightarrow G_j(x^*)\le B_j$.
--
--   **Formalization Note.** The step for pollutant $j$ in round $k$ is `α k * w j`. Emissions are `Inst.totalExt (Inst.constExt g) j`. Convergence of prices is in the product topology on $\mathbb R^J$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor-clamped pricing with steps `α_k w_j` (`w_j > 0`, `α_k Σ_j w_j ‖g_j‖² ≤ μ`, `Σ α_k = ∞`): the prices `λ_k` converge to a corridor-equilibrium price vector `λ̄` for the flow `x*`. -/
theorem section_7_price_corridor_separate_steps_variable_scale_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (hdiv : ¬ Summable α) :
    ∃ lb : J → ℝ, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧ xstar ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) := by sorry

end CarbonPricingTraffic
