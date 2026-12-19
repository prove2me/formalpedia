-- Prove2me | Theorems.hex_3a.hex_da.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_emission_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_emission_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:54:27.997791+00:00
-- url     : https://prove2.me/theorems/3adab591-7f3c-51a0-87a7-376e28f3cd8d
-- title:
--   Corridor pricing with pollutant-specific steps: emissions converge; caps met below the ceiling, exhausted above the floor
-- statement:
--   **Under corridor trial-and-error pricing with pollutant-specific step sizes, emissions converge, and each cap is met or exhausted according to whether the price ends below the ceiling or above the floor.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j\in\mathbb R$, and price corridors $0\le\ell_j\le h_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   Each pollutant has its own step size $\alpha_j>0$. From any $\lambda_0\ge0$, the regulator updates
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha_j(G_j(x(\lambda_k))-B_j)\big)\Big),\qquad\sum_j\alpha_j\|g_j\|^2<2\mu .$$
--   Then there is a corridor equilibrium $(\bar\lambda,\bar x)$ with $\ell\le\bar\lambda\le h$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\ge B_j$ whenever $\bar\lambda_j>\ell_j$, and $G_j(\bar x)\le B_j$ whenever $\bar\lambda_j<h_j$, such that $\lambda_k\to\bar\lambda$ and:
--
--   1. emissions converge: $G_j(x(\lambda_k))\to G_j(\bar x)$ for every $j$;
--   2. **cap compliance below the ceiling:** if $\bar\lambda_j<h_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\le B_j+\varepsilon$;
--   3. **budget exhaustion above the floor:** if $\bar\lambda_j>\ell_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\ge B_j-\varepsilon$.
--
--   Over time, a cap ends up violated only if its ceiling binds, and ends up slack only if its floor binds; otherwise emissions settle at the cap. A common step size is the special case $\alpha_j=\alpha$.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under corridor trial-and-error pricing with per-pollutant steps α_j, Σ α_j ‖g_j‖² < 2μ, emissions converge to those of a corridor equilibrium; caps are eventually met up to ε for pollutants priced below the ceiling and exhausted up to ε for pollutants priced above the floor. -/
theorem section_7_price_corridor_separate_steps_emission_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by sorry

end CarbonPricingTraffic
