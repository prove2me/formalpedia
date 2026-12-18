-- Prove2me | Theorems.hex_06.hex_92.Thm_CarbonPricingTraffic_section_6_3_cordon_monotone
-- name    : CarbonPricingTraffic.section_6_3_cordon_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:52:56.729217+00:00
-- url     : https://prove2.me/theorems/0692901e-9744-5b5b-b1c6-246c19361160
-- title:
--   Cordon pricing: flow into the city center decreases with the permit price
-- statement:
--   This is the cordon-pricing application of Section 6.3.
--
--   Consider a routing instance with feasible flows $F$ and travel times $\tau$ that admit a convex potential $\Phi$ on $F$. Let $C$ be the set of commodity–path pairs $(i,p)$ whose path uses at least one edge of the city center. A single externality class models the city-center permit:
--   $$
--   g_{i,p}=\begin{cases}1,&(i,p)\in C,\\0,&\text{otherwise.}\end{cases}
--   $$
--   For permit prices $0\le\lambda_1<\lambda_2$ and Wardrop equilibria $x^1\in\mathrm{WE}(\lambda_1)$, $x^2\in\mathrm{WE}(\lambda_2)$ for the costs $\tau_{i,p}+\lambda\,g_{i,p}$, the total flow using at least one city-center edge does not increase:
--   $$
--   \sum_{(i,p)\in C}x^2_{i,p}\ \le\ \sum_{(i,p)\in C}x^1_{i,p}.
--   $$
--
--   The paper observes this consequence of Lemma 4.1: with these indicator externalities, the total externality $G(x)=\sum_{i,p}g_{i,p}x_{i,p}$ is exactly the flow permitted to the city center.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.3 (Cordon pricing), p. 39, first paragraph

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Cordon pricing: monotone flow into the city center** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.3, p. 39). Let `C` be the
set of commodity–path pairs whose path uses an edge of the city center, and set `g_{i,p} = 1` if
`(i,p) ∈ C` and `g_{i,p} = 0` otherwise. If `τ` has a convex potential, then for permit prices
`0 ≤ λ₁ < λ₂` and Wardrop equilibria `x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)`, the total flow using at least one
city-center edge does not increase: `∑_{(i,p) ∈ C} x₂_{i,p} ≤ ∑_{(i,p) ∈ C} x₁_{i,p}`. -/
theorem section_6_3_cordon_monotone (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (C : Set N.Path) [DecidablePred (· ∈ C)]
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ (fun ip => if ip ∈ C then 1 else 0) t₁)
    (hx₂ : x₂ ∈ N.WE1 τ (fun ip => if ip ∈ C then 1 else 0) t₂) :
    ∑ ip ∈ Finset.univ.filter (· ∈ C), x₂ ip ≤ ∑ ip ∈ Finset.univ.filter (· ∈ C), x₁ ip := by sorry

end CarbonPricingTraffic
