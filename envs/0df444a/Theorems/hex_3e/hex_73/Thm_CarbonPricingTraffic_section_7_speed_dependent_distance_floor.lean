-- Prove2me | Theorems.hex_3e.hex_73.Thm_CarbonPricingTraffic_section_7_speed_dependent_distance_floor
-- name    : CarbonPricingTraffic.section_7_speed_dependent_distance_floor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:23:58.008169+00:00
-- url     : https://prove2.me/theorems/3e73ca94-dbbe-54ca-9803-c8916e3afb1f
-- title:
--   Time-affine emissions: distance driven is monotone in the price and floored at price $a/c$
-- statement:
--   This result applies the monotonicity of Lemma 4.1 to the speed-dependent emission model suggested in the paper's conclusion.
--
--   Let the travel-time map $\tau$ be monotone on the set $F$ of feasible flows, i.e.
--   $$\sum_p\bigl(\tau_p(x)-\tau_p(y)\bigr)(x_p-y_p)\ge 0\qquad\text{for all }x,y\in F.$$
--   Let the emission per unit of flow on path $p$ be affine in travel time,
--   $$g_p(x)=a\,\ell_p+c\,\tau_p(x),\qquad a>0,\ c\ge0,$$
--   and write $L(x)=\sum_p\ell_p x_p$ for its distance part. $WE(\lambda)$ denotes the Wardrop equilibria for the priced costs $\tau_p+\lambda g_p$, and $WE_\ell(\mu)$ those for the constant externality $\ell$ at price $\mu$.
--
--   1. **Monotonicity.** For prices $0\le\lambda_1<\lambda_2$ and equilibria $x_1\in WE(\lambda_1)$, $x_2\in WE(\lambda_2)$,
--   $$L(x_2)\le L(x_1).$$
--   2. **Floor.** If $c>0$, then for every price $\lambda\ge0$, every $x\in WE(\lambda)$ and every $y\in WE_\ell(a/c)$,
--   $$L(y)\le L(x).$$
--   No carbon price, however high, pushes the distance part of emissions below the level that the constant price $a/c$ on distance alone already achieves.
--
--   When part of the emission scales with time spent on the road, the carbon price acts on route choice only through a saturating effective price. Raising it still never increases the distance-related emissions, but the attainable reduction is capped.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: speed-dependent emission functions; Lemma 4.1, p. 25 (monotonicity)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Distance driven under time-affine emissions: monotonicity and a price-independent floor**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40, speed-dependent emission functions, combined with the
monotonicity of Lemma 4.1, p. 25). Let `τ` be monotone on the feasible flows and let the emissions be
`g_p(x) = a ℓ_p + c τ_p(x)` with `a > 0`, `c ≥ 0`. Write `L(x) = ∑_p ℓ_p x_p` for the
distance part. Then
1. for prices `0 ≤ λ₁ < λ₂` and equilibria `x_k ∈ WE(λ_k)`, `L(x₂) ≤ L(x₁)`;
2. if `c > 0`, then every equilibrium `x ∈ WE(λ)` at any price `λ ≥ 0` satisfies `L(y) ≤ L(x)` for
   every equilibrium `y` of the constant externality `ℓ` at the price `a / c`: no carbon price pushes
   the distance part below what the constant price `a / c` already achieves. -/
theorem section_7_speed_dependent_distance_floor (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (ℓ : N.Path → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a * ℓ ip + c * τ x ip
    (∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ l₁ → l₁ < l₂ → x₁ ∈ N.WE τ g (fun _ => l₁) →
      x₂ ∈ N.WE τ g (fun _ => l₂) → N.G1 ℓ x₂ ≤ N.G1 ℓ x₁) ∧
    (0 < c → ∀ (l : ℝ) (x y : N.Flow), 0 ≤ l → x ∈ N.WE τ g (fun _ => l) →
      y ∈ N.WE1 τ ℓ (a / c) → N.G1 ℓ y ≤ N.G1 ℓ x) := by sorry

end CarbonPricingTraffic
