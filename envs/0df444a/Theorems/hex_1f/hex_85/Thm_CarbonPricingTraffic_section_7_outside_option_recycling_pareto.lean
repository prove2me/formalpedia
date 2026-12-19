-- Prove2me | Theorems.hex_1f.hex_85.Thm_CarbonPricingTraffic_section_7_outside_option_recycling_pareto
-- name    : CarbonPricingTraffic.section_7_outside_option_recycling_pareto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:33:31.103844+00:00
-- url     : https://prove2.me/theorems/1f8537b7-cc0b-57ea-b55d-c9672da40bea
-- title:
--   Recycled carbon pricing is Pareto-improving while a clean outside option stays in use
-- statement:
--   The paper's conclusion models public transport, or forgoing the trip, as an outside option with a prescribed generalized cost, and it names distributional effects of pricing as a next step. This theorem combines the two: when an emission-free outside option remains in use, a carbon price whose revenue is returned per capita makes every commodity better off.
--
--   Consider commodities $i\in I$ with demands $d_i>0$, total demand $D=\sum_i d_i$, path travel times $\tau_q(y)$ and constant emission factors $g_q$. Suppose every commodity $i$ has a path $o_i$, its outside option, whose travel time is a constant $c_i$ (independent of the flow) and whose emission is $g_{o_i}=0$. All other paths may have arbitrary travel times and emissions. Let $x\in WE(\lambda)$ and $x^0\in WE(0)$ be Wardrop equilibria in which every outside option carries positive flow. Write
--   $$\pi_i(\ell,y)=\min_{q\in P_i}\bigl(\tau_q(y)+\ell g_q\bigr),\qquad T(y)=\sum_q\tau_q(y)\,y_q,\qquad \bar e=\frac{G(x)}{D}.$$
--   Then:
--
--   1. $\pi_i(\lambda,x)=\pi_i(0,x^0)=c_i$ for every commodity $i$.
--   2. Total travel time falls by exactly the carbon revenue:
--   $$T(x)=T(x^0)-\lambda\,G(x).$$
--   3. If $\lambda\ge0$ and all $g_q\ge0$, the net cost after per-capita recycling satisfies $\pi_i(\lambda,x)-\lambda\bar e\le\pi_i(0,x^0)$ for every $i$. If moreover $\lambda>0$ and $G(x)>0$, the inequality is strict for every $i$.
--
--   Users are indifferent to the outside option before and after pricing, so the price does not change any commodity's equilibrium cost. The recycled revenue is then a pure gain, and the travel-time savings exactly match it. This generalizes the Pigou example, in which the uncongested route plays the role of the outside option.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: outside option with prescribed generalized cost (public transport); distributional effects of pricing

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Recycled carbon pricing is Pareto-improving when a clean outside option stays in use**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40: outside options "with a prescribed generalized cost" such as public transport, and
"distributional effects of pricing are natural next steps"). Suppose every commodity `i` has a path
`o_i` (the outside option) with constant travel time `c_i` and no emission, and let the remaining
paths have arbitrary travel times and emission factors `g`. Let `x ∈ WE(λ)` and `x₀ ∈ WE(0)` both
use every outside option. With the revenue `λ G(x)` returned per capita (`ē = G(x)/D`):
1. `π_i(λ, x) = π_i(0, x₀) = c_i` for every commodity;
2. total travel time falls by exactly the revenue: `T(x) = T(x₀) − λ G(x)`;
3. if `λ ≥ 0` and `g ≥ 0`, every commodity's net cost `π_i(λ,x) − λ ē` is at most `π_i(0,x₀)`, and
   strictly below it when moreover `λ > 0` and `G(x) > 0`. -/
theorem section_7_outside_option_recycling_pareto (N : Inst) (τ : N.Flow → N.Flow)
    (g0 : N.Path → ℝ) (o : ∀ i, N.P i) (c : N.I → ℝ) (hτo : ∀ y i, τ y ⟨i, o i⟩ = c i)
    (hgo : ∀ i, g0 ⟨i, o i⟩ = 0) (lam : ℝ) (x x₀ : N.Flow) (hx : x ∈ N.WE1 τ g0 lam)
    (h₀ : x₀ ∈ N.WE1 τ g0 0) (hxo : ∀ i, 0 < x ⟨i, o i⟩) (h₀o : ∀ i, 0 < x₀ ⟨i, o i⟩) :
    let π : ℝ → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ y ⟨i, q⟩ + l * g0 ⟨i, q⟩)
    let T : N.Flow → ℝ := fun y => ∑ ip, τ y ip * y ip
    let ebar : ℝ := N.G1 g0 x / ∑ i, N.d i
    (∀ i, π lam x i = c i ∧ π 0 x₀ i = c i) ∧
    T x = T x₀ - lam * N.G1 g0 x ∧
    (0 ≤ lam → (∀ ip, 0 ≤ g0 ip) → ∀ i, π lam x i - lam * ebar ≤ π 0 x₀ i) ∧
    (0 < lam → 0 < N.G1 g0 x → ∀ i, π lam x i - lam * ebar < π 0 x₀ i) := by sorry

end CarbonPricingTraffic
