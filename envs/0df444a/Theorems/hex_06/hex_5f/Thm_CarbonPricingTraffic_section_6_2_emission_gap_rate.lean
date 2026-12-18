-- Prove2me | Theorems.hex_06.hex_5f.Thm_CarbonPricingTraffic_section_6_2_emission_gap_rate
-- name    : CarbonPricingTraffic.section_6_2_emission_gap_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:49:23.27693+00:00
-- url     : https://prove2.me/theorems/065f7201-78b2-59b9-8edc-1d171d95ac92
-- title:
--   Emissions approach the minimum feasible budget at rate $O(1/\lambda)$
-- statement:
--   Let $\tau:F\to\mathbb R^{\mathcal P}$ be **monotone** on the set $F$ of feasible flows, i.e. $\langle\tau(x)-\tau(y),x-y\rangle\ge0$ for all $x,y\in F$. Consider a single externality class with constant factors $g^0_{i,p}$ and total externality $G(x)=\sum_{i,p}g^0_{i,p}x_{i,p}$. Write $\mathrm{WE}(\lambda)$ for the Wardrop equilibria under the priced costs $\tau_{i,p}(x)+\lambda g^0_{i,p}$. Fix any feasible flow $y\in F$. Then:
--
--   1. every $x\in\mathrm{WE}(\lambda)$, for every price $\lambda$, satisfies
--   $$\lambda\bigl(G(x)-G(y)\bigr)\le\langle\tau(y),\,y-x\rangle;$$
--   2. there is a constant $C\ge0$, depending on $y$ but not on the price, such that
--   $$G(x)\le G(y)+\frac{C}{\lambda}\qquad\text{for all }\lambda>0,\ x\in\mathrm{WE}(\lambda).$$
--
--   Take $y$ with minimal emission $G(y)=B_{\min}$. The emission gap $G(x(\lambda))-B_{\min}$ of the equilibria then vanishes at rate $O(1/\lambda)$. This quantifies the computational observation of Section 6.2 that the minimal feasible budget is almost attained within a moderate price range. It also quantifies the high-price behaviour used in Corollary 3.1. No potential, continuity or nonnegativity of $g^0$ is required.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36 (minimal feasible budget almost attained, Figure 4); Corollary 3.1, p. 13; variational-inequality argument of the proof of Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Carbon pricing: emissions approach the minimum at rate `O(1/λ)`** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36: "the
minimal feasible budget ... is almost attained within the depicted price interval"; quantitative form
of the high-price behaviour used in Corollary 3.1, p. 13, proved with the variational-inequality
argument of Lemma 4.1, p. 25). Let `τ` be monotone on `F`, let the single externality class have
constant factors `g0`, and let `y ∈ F` be any feasible flow. Then
1. every `x ∈ WE(λ)` satisfies `λ (G(x) − G(y)) ≤ ⟨τ(y), y − x⟩`;
2. there is a constant `C ≥ 0` such that `G(x) ≤ G(y) + C/λ` for every `λ > 0` and `x ∈ WE(λ)`. -/
theorem section_6_2_emission_gap_rate (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (y : N.Flow) (hy : y ∈ N.feasible) :
    (∀ (t : ℝ) (x : N.Flow), x ∈ N.WE1 τ g0 t →
      t * (N.G1 g0 x - N.G1 g0 y) ≤ ∑ ip, τ y ip * (y ip - x ip)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ N.G1 g0 y + C / t := by sorry

end CarbonPricingTraffic
