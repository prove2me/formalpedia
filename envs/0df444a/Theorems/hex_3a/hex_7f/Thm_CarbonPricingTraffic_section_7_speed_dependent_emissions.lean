-- Prove2me | Theorems.hex_3a.hex_7f.Thm_CarbonPricingTraffic_section_7_speed_dependent_emissions
-- name    : CarbonPricingTraffic.section_7_speed_dependent_emissions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:22:36.812144+00:00
-- url     : https://prove2.me/theorems/3a7fc57a-2efa-5e25-9a22-1ad808995920
-- title:
--   Time-affine emissions are equivalent to a damped constant carbon price $\lambda a/(1+\lambda c)$
-- statement:
--   In the conclusion the paper suggests calibrating the model with speed-dependent emission functions. This theorem treats the simplest such class: emissions that are affine in travel time.
--
--   Consider a network with paths $p$ and travel times $\tau_p(x)$, and suppose the emission per unit of flow on path $p$ is
--   $$g_p(x)=a\,\ell_p+c\,\tau_p(x),\qquad a,c\ge 0.$$
--   The term $a\ell_p$ is a distance-proportional part (for example, path length) and $c\,\tau_p(x)$ is a part proportional to time spent driving. Let $WE(\lambda)$ denote the Wardrop equilibria for the priced costs $\tau_p(x)+\lambda g_p(x)$, and let $WE_\ell(\mu)$ denote the Wardrop equilibria for the constant externality $\ell$ at price $\mu$, i.e. for the costs $\tau_p(x)+\mu\ell_p$. For every price $\lambda\ge 0$:
--
--   1. The two equilibrium sets coincide at the **effective price**
--   $$\mu(\lambda)=\frac{\lambda a}{1+\lambda c},\qquad WE(\lambda)=WE_\ell\bigl(\mu(\lambda)\bigr).$$
--   2. If $a=0$, so that emissions are proportional to travel time, then pricing has no effect: $WE(\lambda)=WE(0)$.
--   3. The effective price $\mu(\lambda)$ is nondecreasing in $\lambda$. If $c>0$, then $\mu(\lambda)\le a/c$ for all $\lambda$.
--
--   All results the paper proves for constant externalities (monotonicity of total externality in the price, minimal-price computation, implementable budgets) therefore transfer to this class of speed-dependent emissions through the reparametrization $\lambda\mapsto\mu(\lambda)$. The saturation $\mu\le a/c$ shows that, when part of the emission scales with travel time, even arbitrarily high prices can only achieve what the constant-externality price $a/c$ achieves.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: speed-dependent emission functions; Definition 2.1 (p. 9) Wardrop equilibrium for priced costs

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Speed-dependent emissions reduce to a damped constant price** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "Calibrating
the model with speed-dependent emission functions"). Suppose the emission of a path is affine in its
travel time, `g_p(x) = a ℓ_p + c τ_p(x)` with `a, c ≥ 0` (a distance part and a time part). Then for
every price `λ ≥ 0`:
1. `WE(λ)` for these emissions equals the equilibrium set of the constant externality `ℓ` at the
   effective price `μ(λ) = λ a / (1 + λ c)`;
2. if `a = 0` (emissions proportional to travel time), pricing has no effect: `WE(λ) = WE(0)`;
3. `μ` is nondecreasing in `λ`, and if `c > 0` it never exceeds `a / c`. -/
theorem section_7_speed_dependent_emissions (N : Inst) (τ : N.Flow → N.Flow) (ℓ : N.Path → ℝ)
    (a c lam : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a * ℓ ip + c * τ x ip
    N.WE τ g (fun _ => lam) = N.WE1 τ ℓ (lam * a / (1 + lam * c)) ∧
    (a = 0 → N.WE τ g (fun _ => lam) = N.WE τ g (fun _ => 0)) ∧
    (∀ lam', lam ≤ lam' → lam * a / (1 + lam * c) ≤ lam' * a / (1 + lam' * c)) ∧
    (0 < c → lam * a / (1 + lam * c) ≤ a / c) := by sorry

end CarbonPricingTraffic
