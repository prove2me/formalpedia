-- Prove2me | Theorems.hex_34.hex_02.Thm_CarbonPricingTraffic_multi_pollutant_market_equilibrium_unit_invariance
-- name    : CarbonPricingTraffic.multi_pollutant_market_equilibrium_unit_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:47:41.432169+00:00
-- url     : https://prove2.me/theorems/34025098-8cf1-5b35-8a90-df5126472628
-- title:
--   Market and corridor equilibria are invariant under per-pollutant changes of emission units
-- statement:
--   **Market and corridor equilibria do not depend on the units in which each pollutant is measured.**
--
--   Consider a traffic network with cost map $\tau$ and pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(x)=\sum_pg_{j,p}x_p$ and budgets $B_j$. Write $\mathrm{WE}(g,\lambda)$ for the Wardrop equilibria of the priced costs $\tau+\sum_j\lambda_jg_j$. Change the unit of pollutant $j$ by a factor $s_j>0$: emission factors and budgets become $s_jg_j$ and $s_jB_j$, and a price $\lambda_j$ per old unit becomes $\lambda_j/s_j$ per new unit. Then for every price vector $\lambda$ and flow $x$:
--
--   1. **Market equilibria.** $(\lambda/s,x)$ is a market equilibrium for $(s\,g,s\,B)$ if and only if $(\lambda,x)$ is a market equilibrium for $(g,B)$. A market equilibrium means: the price is nonnegative, $x$ is a Wardrop equilibrium at that price, every budget is respected, and complementary slackness $\lambda_j(G_j(x)-B_j)=0$ holds for all $j$.
--   2. **Corridor equilibria.** For all floors $\ell$ and ceilings $h$, $(\lambda/s,x)$ is a corridor equilibrium for $(s\,g,s\,B)$ with corridor $[\ell/s,h/s]$ if and only if $(\lambda,x)$ is a corridor equilibrium for $(g,B)$ with corridor $[\ell,h]$. A corridor equilibrium means: $\ell\le\lambda\le h$, $x\in\mathrm{WE}(g,\lambda)$, $G_j(x)\ge B_j$ whenever $\lambda_j>\ell_j$, and $G_j(x)\le B_j$ whenever $\lambda_j<h_j$.
--
--   Here $\lambda/s$, $s\,g$ and $s\,B$ are taken componentwise. Section 6.1 of the source measures emissions by edge length and prices in time units; this theorem justifies such normalizations for several pollutants and for tradable credit markets. The equilibrium flows are unchanged, and only the price axis of each pollutant is rescaled. Every convergence statement for pricing rules can therefore be moved between unit systems. In particular, pollutant-specific step sizes $\alpha w_j$ correspond to a common step after rescaling with $s_j=\sqrt{w_j}$.
--
--   **Formalization Note** Wardrop equilibria are the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`, and budget feasibility is `Inst.Respects`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 6.1, p. 36 (edge length as emission proxy; prices measured in time units); Definition 2.2, p. 9 (feasible budgets); Section 5.3, p. 33 (tradable credit schemes and market equilibria); Section 7 (Conclusion), p. 40 (several pollutants; price corridors)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Changing the unit of each pollutant j by s_j > 0 (g_j ↦ s_j g_j, B_j ↦ s_j B_j, λ_j ↦ λ_j / s_j, corridor bounds divided by s_j) maps market equilibria and corridor equilibria bijectively onto each other, with unchanged flows. -/
theorem multi_pollutant_market_equilibrium_unit_invariance (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : J → N.Path → ℝ) (B : J → ℝ) (s : J → ℝ) (hs : ∀ j, 0 < s j)
    (l : J → ℝ) (x : N.Flow) :
    (((∀ j, 0 ≤ l j / s j) ∧
      x ∈ N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) (fun j => l j / s j) ∧
      N.Respects (Inst.constExt (fun j ip => s j * g j ip)) (fun j => s j * B j) x ∧
      ∀ j, l j / s j * (Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x - s j * B j) = 0) ↔
    ((∀ j, 0 ≤ l j) ∧ x ∈ N.WE τ (Inst.constExt g) l ∧ N.Respects (Inst.constExt g) B x ∧
      ∀ j, l j * (Inst.totalExt (Inst.constExt g) j x - B j) = 0)) ∧
    ∀ lo hi : J → ℝ,
    (((∀ j, lo j / s j ≤ l j / s j ∧ l j / s j ≤ hi j / s j) ∧
      x ∈ N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) (fun j => l j / s j) ∧
      (∀ j, lo j / s j < l j / s j →
        s j * B j ≤ Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x) ∧
      (∀ j, l j / s j < hi j / s j →
        Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x ≤ s j * B j)) ↔
    ((∀ j, lo j ≤ l j ∧ l j ≤ hi j) ∧ x ∈ N.WE τ (Inst.constExt g) l ∧
      (∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x) ∧
      (∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j))) := by sorry

end CarbonPricingTraffic
