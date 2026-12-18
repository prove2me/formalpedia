-- Prove2me | Theorems.hex_2b.hex_c5.Thm_CarbonPricingTraffic_section_4_3_minimal_price_strictly_monotone
-- name    : CarbonPricingTraffic.section_4_3_minimal_price_strictly_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:06:47.784453+00:00
-- url     : https://prove2.me/theorems/2bc52068-efc5-599f-836c-fac9dbd0455b
-- title:
--   Minimal implementing price for strictly monotone travel times
-- statement:
--   Let the travel times $\tau$ be continuous and **strictly monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle>0\qquad\text{for all distinct }x,y\in F,$$
--   and consider a single externality class with constant factors $g^1_{i,p}$, so that $G(x)=\sum_{i,p}g^1_{i,p}x_{i,p}$. Let $B\in\mathbb R$ be a budget, and suppose that for some price $t_0\ge0$ there is a Wardrop equilibrium $x\in\mathrm{WE}(t_0)$ with $G(x)\le B$.
--
--   Then there is a **minimal implementing price** $t^\star\in[0,t_0]$ with the following properties:
--
--   1. For every price $t\ge t^\star$, every $x\in\mathrm{WE}(t)$ satisfies $G(x)\le B$.
--   2. For every price $t\in[0,t^\star)$, every $x\in\mathrm{WE}(t)$ satisfies $G(x)>B$.
--   3. If $t^\star>0$, the budget is met with equality:
--   $$G(x)=B\qquad\text{for every }x\in\mathrm{WE}(t^\star).$$
--
--   After Remark 4.1 the paper uses the monotonicity of the total externality in the price to run a binary search for the minimal $\lambda$ at which an equilibrium respects $B$. This result shows that, under strictly monotone travel times, the target of that search is well defined. The set of implementing prices in $[0,t_0]$ is the closed interval $[t^\star,t_0]$, and at a positive minimal price the budget is binding. In carbon-market terms, the minimal tax is the market-clearing price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.3, paragraph after Remark 4.1, p. 25 (binary search for the minimal λ whose Wardrop equilibrium respects B), for strictly monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The minimal implementing price for strictly monotone travel times** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.3
after Remark 4.1, p. 25: "a simple binary search for the minimal λ for which a corresponding
Wardrop equilibrium respects a given budget B", here for continuous strictly monotone travel
times instead of potential games). Let `τ` be continuous and strictly monotone on `F`, let a single
externality class have constant factors `g1`, and suppose some price `t₀ ≥ 0` has an equilibrium
respecting `B`. Then there is a minimal price `t⋆ ∈ [0, t₀]`: every equilibrium at `t⋆` and at
every larger price respects `B`, every equilibrium at a price in `[0, t⋆)` violates `B`, and if
`t⋆ > 0` the budget is met exactly, `G(x) = B` for every `x ∈ WE(t⋆)`. -/
theorem section_4_3_minimal_price_strictly_monotone (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g1 : N.Path → ℝ) (B t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hB : ∃ x ∈ N.WE1 τ g1 t₀, N.G1 g1 x ≤ B) :
    ∃ ts : ℝ, 0 ≤ ts ∧ ts ≤ t₀ ∧
      (∀ t, ts ≤ t → ∀ x ∈ N.WE1 τ g1 t, N.G1 g1 x ≤ B) ∧
      (∀ t, 0 ≤ t → t < ts → ∀ x ∈ N.WE1 τ g1 t, B < N.G1 g1 x) ∧
      (0 < ts → ∀ x ∈ N.WE1 τ g1 ts, N.G1 g1 x = B) := by sorry

end CarbonPricingTraffic
