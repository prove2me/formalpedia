-- Prove2me | Theorems.hex_30.hex_a0.Thm_CarbonPricingTraffic_section_3_2_carbon_inclusive_poa
-- name    : CarbonPricingTraffic.section_3_2_carbon_inclusive_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:04:17.202021+00:00
-- url     : https://prove2.me/theorems/30a061c1-c9fa-5fd9-9595-51d98f01bbc5
-- title:
--   Carbon price at the social cost of carbon: price of anarchy $\alpha/(1-\beta)$ for the carbon-inclusive social cost
-- statement:
--   Let $\tau$ be $(\alpha,\beta)$-smooth on the set $F$ of feasible flows, with $\alpha\ge1$ and $0\le\beta<1$ (Definition 3.1). That is, $\tau\ge0$ on $F$ and
--   $$\langle\tau(x),y\rangle\le\alpha\langle\tau(y),y\rangle+\beta\langle\tau(x),x\rangle\qquad(x,y\in F).$$
--   Let the emission factors $g_{i,p}\ge0$ be constant, with total emission $G(x)=\sum_{i,p}g_{i,p}x_{i,p}$. Let the carbon price equal the social cost of carbon $\sigma\ge0$. Define the **carbon-inclusive social cost**
--   $$S(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}+\sigma\,G(x).$$
--   Then:
--
--   1. the priced costs $\tau+\sigma g$ are again $(\alpha,\beta)$-smooth;
--   2. every Wardrop equilibrium $x\in\mathrm{WE}(\sigma)$ under the carbon price $\sigma$ satisfies
--   $$S(x)\le\frac{\alpha}{1-\beta}\,S(y)\qquad\text{for every }y\in F.$$
--
--   Thus a uniform carbon price at the social cost of carbon, with no congestion tolls, achieves the carbon-inclusive social optimum up to the price-of-anarchy factor $\alpha/(1-\beta)$ of the travel times. For affine travel times this factor is $4/3$. The emission externality itself is internalized exactly; only congestion remains unpriced.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Definition 3.1 and the PoA bound after it, p. 14; carbon pricing model, Section 1, p. 4; Pigouvian pricing, Section 1.2, p. 8

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Carbon pricing at the social cost of carbon is efficient up to the smoothness bound**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Definition 3.1 and the price-of-anarchy bound after it, p. 14, applied to the carbon-pricing model of
Section 1, p. 4, and the Pigouvian pricing of Section 1.2, p. 8). Let `τ` be `(α, β)`-smooth with
`α ≥ 1`, let the emission factors `g_{i,p} ≥ 0` be constant, and let the carbon price `σ ≥ 0` equal
the social cost of carbon. Then the priced costs `τ + σ g` are again `(α, β)`-smooth, and every
Wardrop equilibrium `x ∈ WE(σ)` has carbon-inclusive social cost `S(x) = ⟨τ(x), x⟩ + σ G(x)` at most
`α / (1 − β)` times `S(y)` for every feasible flow `y`. -/
theorem section_3_2_carbon_inclusive_poa (N : Inst) (τ : N.Flow → N.Flow) (α β : ℝ)
    (hs : IsSmooth N τ α β) (hα : 1 ≤ α) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (σ : ℝ)
    (hσ : 0 ≤ σ) :
    IsSmooth N (fun z ip => τ z ip + σ * g0 ip) α β ∧
      ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
        ∑ ip, τ x ip * x ip + σ * N.G1 g0 x ≤ α / (1 - β) * (∑ ip, τ y ip * y ip + σ * N.G1 g0 y) := by sorry

end CarbonPricingTraffic
