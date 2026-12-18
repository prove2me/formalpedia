-- Prove2me | Theorems.hex_04.hex_74.Thm_CarbonPricingTraffic_section_5_3_capped_market_equilibrium
-- name    : CarbonPricingTraffic.section_5_3_capped_market_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:31:59.692681+00:00
-- url     : https://prove2.me/theorems/0474495e-124b-5469-a889-b000e667c473
-- title:
--   Equilibria of price-capped credit markets
-- statement:
--   Let the travel time function $\tau$ and the externality functions $g_j$ ($j\in J$) be continuous on the set $F$ of feasible flows, with totals $G_j(x)=\langle g_j(x),x\rangle$. Let $B\in\mathbb R^J$ be an arbitrary budget vector and $\Lambda>0$ a price ceiling. Then there are prices $\lambda\in[0,\Lambda]^J$ and a Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ such that for every class $j\in J$:
--
--   1. if the budget is not exhausted, $G_j(x)<B_j$, then $\lambda_j=0$;
--   2. if the budget is exceeded, $G_j(x)>B_j$, then $\lambda_j=\Lambda$.
--
--   This is the equilibrium of a tradable credit market (Section 5.3) in which every credit price is capped at $\Lambda$, as in hybrid cap-and-trade schemes with a price ceiling. No feasibility, smoothness, potential, or sign assumptions are needed. Whenever a priori bounds exclude $\lambda_j=\Lambda$ (for example, under strict feasibility and constant or smooth externalities), it yields market equilibria in the sense of Section 5.3, and implementability results in the spirit of Theorems 3.2 and 3.4.
--
--   **Formalization Note.** $G_j$ is `Inst.totalExt g j`; continuity is continuity on $F$.
-- source:
--   Fixed-point core of the market equilibrium of tradable credit schemes, Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (pp. 33-34), via the existence of Wardrop equilibria for continuous costs (Lemma 3.1, p. 10)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Equilibria of price-capped credit markets** (the fixed-point core behind market equilibria
of tradable credit schemes, Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34, obtained through the existence of Wardrop
equilibria, Lemma 3.1, p. 10). Let `τ` and every `g_j` be continuous on `F`, let `B ∈ ℝ^J` be any
budget vector and `Λ > 0` a price ceiling. Then there are prices `λ ∈ [0, Λ]^J` and `x ∈ WE(λ)`
such that for every class `j`: if `G_j(x) < B_j` then `λ_j = 0`, and if `G_j(x) > B_j` then
`λ_j = Λ`. -/
theorem section_5_3_capped_market_equilibrium (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ContinuousOn (g j) N.feasible) (B : J → ℝ) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j ∧ price j ≤ Λ) ∧ ∃ x ∈ N.WE τ g price,
      ∀ j, (Inst.totalExt g j x < B j → price j = 0) ∧ (B j < Inst.totalExt g j x → price j = Λ) := by sorry

end CarbonPricingTraffic
