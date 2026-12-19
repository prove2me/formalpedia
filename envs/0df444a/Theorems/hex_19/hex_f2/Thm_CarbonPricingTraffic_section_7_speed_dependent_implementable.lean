-- Prove2me | Theorems.hex_19.hex_f2.Thm_CarbonPricingTraffic_section_7_speed_dependent_implementable
-- name    : CarbonPricingTraffic.section_7_speed_dependent_implementable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:04:44.425338+00:00
-- url     : https://prove2.me/theorems/19f287f9-99fc-51a3-99b6-74bac590de66
-- title:
--   Time-affine emissions: carbon prices implement exactly the distance-priced equilibria below $a/c$
-- statement:
--   Section 7 of the paper names speed-dependent emission functions as a natural extension of the model. This theorem identifies exactly which traffic flows a carbon price can implement when emissions are affine in travel time.
--
--   Consider a non-atomic routing game with commodities $i\in I$, demands $d_i>0$, path sets $\mathcal P_i$ and path travel-time functions $\tau_p(x)$. Every path $p$ has a length $\ell_p$. Emissions are distance-based plus time-based:
--
--   $$
--   g_p(x)=a\,\ell_p+c\,\tau_p(x),\qquad a>0,\ c\ge 0 .
--   $$
--
--   For a carbon price $\lambda\ge0$, let $\mathrm{WE}(\lambda)$ be the set of Wardrop equilibria for the priced costs $\tau_p(x)+\lambda g_p(x)$. For a distance price $\mu\ge0$, let $\mathrm{WE}_\ell(\mu)$ be the set of Wardrop equilibria for $\tau_p(x)+\mu\,\ell_p$. The theorem has two parts.
--
--   1. For every $\mu\ge0$ with $c\mu<a$, the carbon price
--
--   $$
--   \lambda=\frac{\mu}{a-c\mu}\ \ge 0 \quad\text{satisfies}\quad \mathrm{WE}(\lambda)=\mathrm{WE}_\ell(\mu).
--   $$
--
--   2. A flow $x$ is a Wardrop equilibrium for some carbon price $\lambda\ge0$ if and only if it is a Wardrop equilibrium of the distance-priced game for some $\mu\ge0$ with $c\mu<a$.
--
--   So with time-dependent emissions the carbon price implements exactly the distance-priced equilibria strictly below the saturation level $\mu=a/c$, and no others. When $c=0$ there is no restriction. The map $\lambda\mapsto\lambda a/(1+\lambda c)$ is a bijection from $[0,\infty)$ onto $[0,a/c)$ with inverse $\mu\mapsto\mu/(a-c\mu)$.
--
--   **Formalization Note** The emission vector is modelled as a single externality (`Unit`-indexed), and $\mathrm{WE}_\ell(\mu)$ is `N.WE1 τ ℓ μ`, the equilibria for one constant externality at price $\mu$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: speed-dependent emission functions; Definition 2.1 (p. 9) Wardrop equilibrium for priced costs; Section 3.1 (implementability)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Which flows a carbon price can implement under time-affine emissions** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40,
speed-dependent emission functions; implementability of flows, Definition 2.2 and Section 3.1,
pp. 9–11). Let the emissions be `g_p(x) = a ℓ_p + c τ_p(x)` with `a > 0`, `c ≥ 0`. Then
1. for every distance price `μ ≥ 0` with `c μ < a`, the carbon price `λ = μ / (a − c μ) ≥ 0` has
   `WE(λ) = WE_ℓ(μ)`, the equilibria of the constant externality `ℓ` at price `μ`;
2. a flow is an equilibrium for some carbon price `λ ≥ 0` iff it is an equilibrium of `ℓ` for some
   price `μ ≥ 0` with `c μ < a`: the carbon price implements exactly the distance-priced equilibria
   below the saturation level `a / c`. -/
theorem section_7_speed_dependent_implementable (N : Inst) (τ : N.Flow → N.Flow) (ℓ : N.Path → ℝ)
    (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a * ℓ ip + c * τ x ip
    (∀ μ : ℝ, 0 ≤ μ → c * μ < a →
      0 ≤ μ / (a - c * μ) ∧ N.WE τ g (fun _ => μ / (a - c * μ)) = N.WE1 τ ℓ μ) ∧
    (∀ x : N.Flow, (∃ lam : ℝ, 0 ≤ lam ∧ x ∈ N.WE τ g (fun _ => lam)) ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ c * μ < a ∧ x ∈ N.WE1 τ ℓ μ) := by sorry

end CarbonPricingTraffic
