-- Prove2me | Theorems.hex_0d.hex_08.Thm_CarbonPricingTraffic_section_1_2_credit_scheme_carbon_optimum
-- name    : CarbonPricingTraffic.section_1_2_credit_scheme_carbon_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:05:03.229627+00:00
-- url     : https://prove2.me/theorems/0d082dee-ba7d-53b2-bf6a-e7a652b90c76
-- title:
--   A tradable credit scheme implements the carbon-inclusive social optimum
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a differentiable travel-time function $t_e$ with derivative $t'_e$, and path $p$ of commodity $i$ has travel time $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$. Paths have constant emission factors $g_{i,p}$, and $\sigma$ is the social cost of carbon. Suppose $x^*\in F$ minimizes the carbon-inclusive social cost
--   $$S(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}+\sigma\sum_{i,p}g_{i,p}x_{i,p}$$
--   over $F$, and let $\theta_e=x^*_e\,t'_e(x^*_e)$. Consider the tradable credit scheme $(B,\kappa)$ that charges
--   $$\kappa_{i,p}=\sum_{e\in p}\theta_e+\sigma\,g_{i,p}$$
--   credits for a trip on $p$ and issues
--   $$B=\sum_{i,p}\kappa_{i,p}\,x^*_{i,p}$$
--   credits. Then $(x^*,1)$ is a **market equilibrium** of $(B,\kappa)$: $x^*\in\mathrm{WE}(1)$, the budget is respected, and complementary slackness holds.
--
--   This extends Yang and Wang's observation that credit schemes can attain the social optimum to the carbon-inclusive optimum. A single permit market whose charges bundle the congestion externality and the monetized carbon emission clears at price $1$ exactly at the optimum.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Yang and Wang: credit schemes attaining social optimum flows; Beckmann et al. marginal-cost tolls); tradable credit schemes, Section 1, pp. 4-5, and Section 5.3, p. 33; carbon pricing, Section 1, p. 4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **A tradable credit scheme can implement the carbon-inclusive social optimum** (Yang and Wang,
as cited in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1.2, p. 8, "whether the credit scheme can be chosen to attain desirable
market-equilibrium flows, such as social optimum flows", for the carbon-inclusive social cost of the
carbon-pricing model, Section 1, p. 4; tradable credit schemes, Section 1, pp. 4-5, and Section 5.3,
p. 33). Let `E` be a finite set of edges, `uses (i,p) e` say that path `p` of commodity `i` uses `e`,
every edge a differentiable separable travel time `t_e` with derivative `t'_e`,
`τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)`, constant emission factors `g_{i,p}` and social cost of carbon `σ`.
Let `x*` minimize `⟨τ(x), x⟩ + σ G(x)` over `F`, let `θ_e = x*_e t'_e(x*_e)`, and charge
`κ_{i,p} = ∑_{e ∈ p} θ_e + σ g_{i,p}` credits per trip on `p`, issuing the budget
`B = ∑ κ_{i,p} x*_{i,p}`. Then `(x*, 1)` is a market equilibrium of the credit scheme `(B, κ)`. -/
theorem section_1_2_credit_scheme_carbon_optimum (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (g0 : N.Path → ℝ) (σ : ℝ) (xs : N.Flow)
    (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    let κ : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), θ e + σ * g0 ip
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + σ * N.G1 g0 xs ≤
      ∑ ip, τ y ip * y ip + σ * N.G1 g0 y) →
      N.IsMarketEquilibrium τ κ (N.G1 κ xs) xs 1 := by sorry

end CarbonPricingTraffic
