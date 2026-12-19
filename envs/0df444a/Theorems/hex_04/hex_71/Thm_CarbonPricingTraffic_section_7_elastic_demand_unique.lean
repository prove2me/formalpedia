-- Prove2me | Theorems.hex_04.hex_71.Thm_CarbonPricingTraffic_section_7_elastic_demand_unique
-- name    : CarbonPricingTraffic.section_7_elastic_demand_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:27:35.864406+00:00
-- url     : https://prove2.me/theorems/0471a569-7c0c-548b-99fd-e52abd7f42a2
-- title:
--   Elastic demand: equilibrium costs and demands are unique under monotone priced costs
-- statement:
--   Section 7 of the paper discusses games with elastic road demand, citing Florian and Nguyen and Dafermos. It also proposes calibrating with observed demand elasticities. This theorem shows that elastic-demand equilibria are well determined: for every monotone generalized cost (in particular the priced cost $\tau+\lambda g$ with monotone $\tau$ and constant $g$, at any carbon price), equilibrium costs and demands are unique.
--
--   Consider a routing game with commodities $i$, path sets $\mathcal P_i$ and a cost map $c$ that is monotone on nonnegative flows:
--
--   $$
--   \sum_p\bigl(c_p(z)-c_p(w)\bigr)(z_p-w_p)\ge0 .
--   $$
--
--   Each commodity has a strictly decreasing demand function $D_i:\mathbb R\to\mathbb R$: the number of trips undertaken when the generalized cost of the trip is $u$. For a flow $z$, write $\pi_i(z)=\min_{p\in\mathcal P_i}c_p(z)$. A flow $x$ is an *elastic-demand equilibrium with demands $d$* if
--
--   1. $x$ is a Wardrop equilibrium of the game with demands $d$ (all $d_i>0$), and
--   2. $d_i=D_i(\pi_i(x))$ for every commodity $i$.
--
--   **Theorem.** If $x$ (with demands $d$) and $y$ (with demands $d'$) are elastic-demand equilibria, then
--
--   $$
--   \pi_i(x)=\pi_i(y)\quad\text{and}\quad d_i=d'_i\qquad\text{for all commodities } i .
--   $$
--
--   So the demand response to a carbon price is unambiguous, even when the equilibrium path flows are not unique.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), pp. 39-40: games with elastic road demand (Florian-Nguyen [22], Dafermos [15]), observed demand elasticities

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Elastic demand: equilibrium costs and demands are unique** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: games
with elastic road demand, Florian and Nguyen [22], Dafermos [15], and "observed demand
elasticities"). Let the (priced) cost `c` be monotone on nonnegative flows and let every
commodity `i` have a strictly decreasing demand function `D_i`. Call `x` an elastic-demand
equilibrium with demands `d` if `x` is a Wardrop equilibrium for the demands `d` and
`d_i = D_i(π_i(x))`, where `π_i(x) = min_p c_{i,p}(x)` is the equilibrium cost of commodity `i`.
Then any two elastic-demand equilibria have the same equilibrium costs and the same demands. -/
theorem section_7_elastic_demand_unique (N : Inst) (c : N.Flow → N.Flow)
    (hmon : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      0 ≤ ∑ ip, (c x ip - c y ip) * (x ip - y ip))
    (D : N.I → ℝ → ℝ) (hD : ∀ i, StrictAnti (D i))
    (d₁ d₂ : N.I → ℝ) (h₁ : ∀ i, 0 < d₁ i) (h₂ : ∀ i, 0 < d₂ i) :
    let N₁ : Inst := { N with d := d₁, d_pos := h₁ }
    let N₂ : Inst := { N with d := d₂, d_pos := h₂ }
    let π : N.Flow → N.I → ℝ := fun z i => Finset.univ.inf' Finset.univ_nonempty
      (fun p : N.P i => c z ⟨i, p⟩)
    ∀ x y : N.Flow, N₁.IsWardrop c x → N₂.IsWardrop c y →
      (∀ i, d₁ i = D i (π x i)) → (∀ i, d₂ i = D i (π y i)) →
      (∀ i, π x i = π y i) ∧ (∀ i, d₁ i = d₂ i) := by sorry

end CarbonPricingTraffic
