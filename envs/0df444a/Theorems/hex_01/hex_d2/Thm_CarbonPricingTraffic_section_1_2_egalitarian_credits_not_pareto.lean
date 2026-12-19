-- Prove2me | Theorems.hex_01.hex_d2.Thm_CarbonPricingTraffic_section_1_2_egalitarian_credits_not_pareto
-- name    : CarbonPricingTraffic.section_1_2_egalitarian_credits_not_pareto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:28:59.212924+00:00
-- url     : https://prove2.me/theorems/01d2af42-5d47-5e50-8da7-65f3192a86df
-- title:
--   Egalitarian credit allocation can hurt captive emitters; a need-based one is Pareto-improving
-- statement:
--   This example shows that the way credits are distributed decides whether a tradable credit scheme is Pareto-improving. It complements the existence criterion for Pareto-improving allocations studied by Yang and Wang [62] (Section 1.2 of the paper).
--
--   There are two commodities, each with demand $1$.
--
--   - **Commodity 0 (Pigou's network).** Path $0$ has travel time $x_{0,0}$ (its own load) and requires $1$ credit per traveller. Path $1$ has constant travel time $1$ and requires no credit.
--   - **Commodity 1 (captive emitter).** Both of its paths have travel time $1$ and require $1$ credit per traveller, so its users have no credit-free alternative.
--
--   Let $0<p\le1$ be the credit price, $x\in WE(p)$ an equilibrium at that price and $x^0\in WE(0)$ an equilibrium without credits. Write $\pi_i(\ell,y)$ for the minimum priced path cost of commodity $i$ and $G(x)$ for the number of credits used. Then:
--
--   1. $x_{0,0}=1-p$ and $G(x)=2-p$, so $(x,p)$ is a market equilibrium for the budget $B=2-p$.
--   2. $\pi_0(p,x)=1$, $\pi_1(p,x)=1+p$ and $\pi_0(0,x^0)=\pi_1(0,x^0)=1$.
--   3. Under the **egalitarian allocation** $\kappa_0=\kappa_1=G(x)/2$ (which hands out exactly $G(x)$ credits) the captive commodity is strictly worse off than without the scheme:
--   $$\pi_1(0,x^0)=1<1+\tfrac{p^2}{2}=\pi_1(p,x)-p\,\kappa_1 .$$
--   4. The **need-based allocation** $\kappa_0=1-p$, $\kappa_1=1$ hands out the same number of credits and is Pareto-improving:
--   $$\pi_i(p,x)-p\,\kappa_i\le\pi_i(0,x^0)\qquad (i=0,1).$$
--
--   In addition, $WE(p)$ is nonempty for every $0\le p\le1$.
--
--   So even when total travel time falls and some allocation is Pareto-improving, the egalitarian per-capita allocation can still harm the users who cannot avoid emitting. Distributional outcomes depend on the allocation rule, not only on the cap.
-- source:
--   H. Yang and X. Wang, Managing network mobility with tradable credits, Transportation Res. Part B 45(3):580-594, 2011 (Pareto-improving credit schemes), cited as [62] in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8; credit market of Section 5.3, p. 33; Pigou's example

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Egalitarian credit allocation need not be Pareto-improving, a need-based one is**
(distributional side of tradable credit schemes, Yang and Wang, Transportation Res. Part B 45(3)
(2011) 580–594, cited as [62] in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8; credit market of Section 5.3, p. 33).
Two commodities of demand `1` each. Commodity `0` is Pigou's network: path `0` has travel time
`x_{0,0}` and needs `1` credit, path `1` has travel time `1` and needs none. Commodity `1` is captive:
both of its paths have travel time `1` and need `1` credit. For a credit price `0 < p ≤ 1`, every
equilibrium `x ∈ WE(p)` and every untolled equilibrium `x₀ ∈ WE(0)`:
1. `x_{0,0} = 1 − p` and the credits used are `G(x) = 2 − p` (the market-clearing budget);
2. the equilibrium costs are `π_0(p) = 1`, `π_1(p) = 1 + p` and `π_0(0) = π_1(0) = 1`;
3. under the egalitarian allocation `κ_0 = κ_1 = G(x)/2` the captive commodity is strictly worse off:
   `π_1(0) < π_1(p) − p κ_1`;
4. the need-based allocation `κ_0 = 1 − p`, `κ_1 = 1` distributes the same budget and is
   Pareto-improving: `π_i(p) − p κ_i ≤ π_i(0)` for both commodities.
Moreover `WE(p)` is nonempty for every `0 ≤ p ≤ 1`. -/
theorem section_1_2_egalitarian_credits_not_pareto :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.1 : Fin 2) = 0 ∧ (ip.2 : Fin 2) = 0 then x ⟨(0 : Fin 2), (0 : Fin 2)⟩ else 1
    let g : N.Path → ℝ := fun ip => if (ip.1 : Fin 2) = 0 ∧ (ip.2 : Fin 2) = 1 then 0 else 1
    let π : ℝ → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ y ⟨i, q⟩ + l * g ⟨i, q⟩)
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (N.WE1 τ g p).Nonempty) ∧
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ x ∈ N.WE1 τ g p, ∀ x₀ ∈ N.WE1 τ g 0,
      x ⟨(0 : Fin 2), (0 : Fin 2)⟩ = 1 - p ∧ N.G1 g x = 2 - p ∧
      π p x (0 : Fin 2) = 1 ∧ π p x (1 : Fin 2) = 1 + p ∧
      π 0 x₀ (0 : Fin 2) = 1 ∧ π 0 x₀ (1 : Fin 2) = 1 ∧
      (∑ i, N.d i * (N.G1 g x / 2) = N.G1 g x ∧
        π 0 x₀ (1 : Fin 2) < π p x (1 : Fin 2) - p * (N.G1 g x / 2)) ∧
      ∃ κ : N.I → ℝ, κ (0 : Fin 2) = 1 - p ∧ κ (1 : Fin 2) = 1 ∧
        ∑ i, N.d i * κ i = N.G1 g x ∧ ∀ i, π p x i - p * κ i ≤ π 0 x₀ i := by sorry

end CarbonPricingTraffic
