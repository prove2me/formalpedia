-- Prove2me | Theorems.hex_3f.hex_45.Thm_CarbonPricingTraffic_section_7_price_corridor_equilibrium_exists
-- name    : CarbonPricingTraffic.section_7_price_corridor_equilibrium_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:48:26.175587+00:00
-- url     : https://prove2.me/theorems/3f459540-8212-5fe8-a9fa-ae0aba2a0360
-- title:
--   Corridor equilibria of credit markets with price floors and ceilings always exist
-- statement:
--   Emissions trading systems for road transport, such as the EU's ETS-II mentioned in the source's introduction, may combine budgets with a price floor and a price ceiling. This result shows that such a corridor market always has an equilibrium, whatever the budgets.
--
--   Let $\tau$ be continuous on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j\in\mathbb R$. For each pollutant fix a price corridor $0\le\ell_j\le h_j$. Then there exist prices $\lambda^*$ with $\ell_j\le\lambda^*_j\le h_j$ and a Wardrop equilibrium
--   $$x^*\in\mathrm{WE}\Big(\tau+\sum_j\lambda^*_jg_j\Big)$$
--   such that for every pollutant $j$:
--
--   1. if $\lambda^*_j>\ell_j$ (the price is above its floor), then $G_j(x^*)\ge B_j$;
--   2. if $\lambda^*_j<h_j$ (the price is below its ceiling), then $G_j(x^*)\le B_j$.
--
--   In such a corridor equilibrium, the budget binds whenever the price lies strictly inside the corridor. The budget may be undershot only at the floor and exceeded only at the ceiling. Unlike market equilibria of plain credit schemes, corridor equilibria exist even when no feasible flow respects the budgets.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Section 1, p. 3 (ETS-II for road transport); Section 7 (Conclusion), p. 40 (several pollutants)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Corridor equilibria of credit markets with price floors and ceilings always exist**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 5.3, pp. 33–34, market equilibria of tradable credit schemes; Section 1, p. 3, emissions
trading for road transport (ETS-II); Section 7, p. 40, several pollutants). Let `τ` be continuous on
the feasible set, `g_j` constant emission factors of `J` pollutants with budgets `B_j`, and
`0 ≤ lo_j ≤ hi_j` a price corridor for each pollutant. Then there are prices `λ*` with
`lo ≤ λ* ≤ hi` and an equilibrium `x* ∈ WE(τ + Σ_j λ*_j g_j)` such that `G_j(x*) ≥ B_j` whenever
`λ*_j > lo_j`, and `G_j(x*) ≤ B_j` whenever `λ*_j < hi_j`. No feasibility assumption on the budgets
is needed. -/
theorem section_7_price_corridor_equilibrium_exists (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g : J → N.Path → ℝ) (B : J → ℝ)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j) :
    ∃ ls : J → ℝ, (∀ j, lo j ≤ ls j ∧ ls j ≤ hi j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g) ls,
      (∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j x) ∧
      (∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j) := by sorry

end CarbonPricingTraffic
