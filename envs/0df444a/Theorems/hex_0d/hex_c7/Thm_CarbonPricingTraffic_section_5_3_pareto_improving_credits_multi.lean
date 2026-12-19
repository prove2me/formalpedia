-- Prove2me | Theorems.hex_0d.hex_c7.Thm_CarbonPricingTraffic_section_5_3_pareto_improving_credits_multi
-- name    : CarbonPricingTraffic.section_5_3_pareto_improving_credits_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:31:57.600661+00:00
-- url     : https://prove2.me/theorems/0dc7ba5f-2165-5b99-87bc-cf7239bd7c61
-- title:
--   Multi-type credit schemes: equal-gains allocation and the Pareto criterion $T(x)\le T(x^0)$
-- statement:
--   This theorem extends the Pareto-improving credit criterion of Yang and Wang [62] (Section 1.2 of the paper) to several credit types, in the multi-externality setting of Section 5.3. It also exhibits an allocation that spreads the welfare change equally across commodities.
--
--   Consider commodities $i\in I$ with demands $d_i>0$ and total demand $D=\sum_i d_i$, travel times $\tau_q(y)$ on paths $q$, and credit types $j\in J$. A unit of flow on path $q$ needs $g_{j,q}$ credits of type $j$, credit type $j$ trades at price $p_j$, and the authority issues $B_j$ credits of type $j$. A user of commodity $i$ is endowed with $\kappa_{i,j}$ credits of type $j$, where
--   $$\sum_{i\in I} d_i\,\kappa_{i,j}=B_j\qquad(j\in J).$$
--   Let $x\in WE(p)$ be a market equilibrium that uses every credit, i.e. $G_j(x)=\sum_q g_{j,q}x_q=B_j$ for all $j$, and let $x^0\in WE(0)$ be an equilibrium without credits. Write
--   $$\pi_i(\ell,y)=\min_{q\in P_i}\Bigl(\tau_q(y)+\sum_{j}\ell_j\,g_{j,q}\Bigr),\qquad T(y)=\sum_q\tau_q(y)\,y_q .$$
--   The net cost of commodity $i$ is $\pi_i(p,x)-\sum_j p_j\kappa_{i,j}$.
--
--   1. For every allocation $\kappa$ satisfying the budget constraints,
--   $$\sum_{i}d_i\Bigl(\pi_i(p,x)-\sum_j p_j\kappa_{i,j}-\pi_i(0,x^0)\Bigr)=T(x)-T(x^0).$$
--   2. If some price $p_j$ is positive and $I\neq\emptyset$, there is an allocation under which every commodity's net cost changes by the same amount:
--   $$\pi_i(p,x)-\sum_j p_j\kappa_{i,j}-\pi_i(0,x^0)=\frac{T(x)-T(x^0)}{D}\qquad\text{for all }i .$$
--   3. If some price is positive, a Pareto-improving allocation (net cost at most $\pi_i(0,x^0)$ for every $i$) exists if and only if $T(x)\le T(x^0)$.
--
--   The credits act as lump-sum transfers that exactly offset aggregate credit payments, so the welfare effect of the scheme as a whole is the change in total travel time. Any such change can be shared equally among all users.
-- source:
--   H. Yang and X. Wang, Managing network mobility with tradable credits, Transportation Res. Part B 45(3):580-594, 2011 (Pareto-improving credit schemes), cited as [62] in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8; multi-externality credit markets, Section 5.3, p. 33

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pareto-improving allocations for multi-type credit schemes, with equal gains** (Yang and Wang,
Managing network mobility with tradable credits, Transportation Res. Part B 45(3) (2011) 580–594,
cited as [62] in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1.2, p. 8; several credit types as in the multi-externality markets of
Section 5.3, p. 33). There are credit types `j ∈ J` with constant per-path charges `g_j`, prices
`p_j` and budgets `B_j`; commodity `i` receives `κ_{i,j}` credits of type `j` per user, with
`∑_i d_i κ_{i,j} = B_j`. Let `x ∈ WE(p)` use all credits (`G_j(x) = B_j` for all `j`) and let
`x₀ ∈ WE(0)`. With `π_i(ℓ, y) = min_{q ∈ P_i} (τ_q(y) + ∑_j ℓ_j g_{j,q})`, total travel time `T`
and total demand `D = ∑_i d_i`:
1. for every allocation, `∑_i d_i (π_i(p,x) − ∑_j p_j κ_{i,j} − π_i(0,x₀)) = T(x) − T(x₀)`;
2. if some price is positive and there is at least one commodity, there is an allocation under which
   every commodity's net cost changes by exactly `(T(x) − T(x₀)) / D`;
3. if some price is positive, a Pareto-improving allocation exists iff `T(x) ≤ T(x₀)`. -/
theorem section_5_3_pareto_improving_credits_multi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (p B : J → ℝ) (x x₀ : N.Flow)
    (hx : x ∈ N.WE τ (Inst.constExt g0) p) (h₀ : x₀ ∈ N.WE τ (Inst.constExt g0) 0)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g0) j x = B j) :
    let π : (J → ℝ) → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty
        (fun q : N.P i => τ y ⟨i, q⟩ + ∑ j, l j * g0 j ⟨i, q⟩)
    let T : N.Flow → ℝ := fun y => ∑ ip, τ y ip * y ip
    (∀ κ : N.I → J → ℝ, (∀ j, ∑ i, N.d i * κ i j = B j) →
      ∑ i, N.d i * (π p x i - ∑ j, p j * κ i j - π 0 x₀ i) = T x - T x₀) ∧
    ((∃ j, 0 < p j) → Nonempty N.I → ∃ κ : N.I → J → ℝ, (∀ j, ∑ i, N.d i * κ i j = B j) ∧
      ∀ i, π p x i - ∑ j, p j * κ i j - π 0 x₀ i = (T x - T x₀) / ∑ i, N.d i) ∧
    ((∃ j, 0 < p j) → ((∃ κ : N.I → J → ℝ, (∀ j, ∑ i, N.d i * κ i j = B j) ∧
      ∀ i, π p x i - ∑ j, p j * κ i j ≤ π 0 x₀ i) ↔ T x ≤ T x₀)) := by sorry

end CarbonPricingTraffic
