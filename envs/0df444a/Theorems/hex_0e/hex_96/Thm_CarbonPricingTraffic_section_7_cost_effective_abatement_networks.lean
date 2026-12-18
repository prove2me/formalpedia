-- Prove2me | Theorems.hex_0e.hex_96.Thm_CarbonPricingTraffic_section_7_cost_effective_abatement_networks
-- name    : CarbonPricingTraffic.section_7_cost_effective_abatement_networks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:54:27.194641+00:00
-- url     : https://prove2.me/theorems/0e962745-5786-5411-b2e0-cd3027875018
-- title:
--   Cost-effectiveness of carbon pricing: $4/3$ in affine and $\approx 2.151$ in BPR networks
-- statement:
--   Let $E$ be a finite set of edges with loads $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$. Let the externality factors $g_{i,p}$ be constant, with total externality $G(x)=\sum_{i,p}g_{i,p}x_{i,p}$. Write $T(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}$ for the total travel time, where $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$. Fix a price $t\ge0$, a Wardrop equilibrium $x\in\mathrm{WE}(t)$, and a feasible flow $y$ with $G(y)\le G(x)$. Then:
--
--   1. **affine networks** — if $t_e(z)=a_ez+b_e$ with $a_e,b_e\ge0$, then
--   $$T(x)\le\tfrac43\,T(y);$$
--   2. **BPR networks** (equation (15)) — if $t_e(z)=A_e\bigl(1+B_e(z/C_e)^4\bigr)$ with $A_e,B_e\ge0$ and $C_e>0$, then
--   $$T(x)\le\frac{1}{1-\frac45\,5^{-1/4}}\,T(y)\approx2.151\,T(y).$$
--
--   In both network classes used in the paper's discussion, whatever emission reduction a carbon price achieves, it is achieved at a total travel time within a constant factor of the cheapest way to reach that emission level.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 39; Roughgarden-Tardos 4/3 bound, p. 14; BPR travel times, Section 6.1, p. 35, equation (15)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Cost-effectiveness of carbon pricing in affine and BPR networks** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 39, with the
Roughgarden–Tardos factor `4/3` for affine functions, p. 14, and the BPR travel times (15) of
Section 6.1, p. 35). Let `E` be a finite set of edges, `uses (i,p) e` say that path `p` of commodity
`i` uses edge `e`, `x_e` the edge loads, and let the externality factors `g_{i,p}` be constant. For a
price `t ≥ 0`, a Wardrop equilibrium `x ∈ WE(t)` and any feasible `y` with `G(y) ≤ G(x)`:
1. with affine edge travel times `a_e z + b_e` (`a_e, b_e ≥ 0`): `T(x) ≤ 4/3 · T(y)`;
2. with BPR edge travel times `A_e (1 + B_e (z/C_e)^4)` (`A_e, B_e ≥ 0`, `C_e > 0`):
   `T(x) ≤ 1/(1 − 4/5 · 5^{−1/4}) · T(y)` (≈ `2.151 · T(y)`),
where `T(z) = ∑_{(i,p)} τ_{i,p}(z) z_{i,p}` is the total travel time. -/
theorem section_7_cost_effective_abatement_networks (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (g0 : N.Path → ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    (∀ a b : E → ℝ, (∀ e, 0 ≤ a e) → (∀ e, 0 ≤ b e) →
      let τ : N.Flow → N.Flow := fun x ip =>
        ∑ e ∈ Finset.univ.filter (uses ip), (a e * load x e + b e)
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ N.WE1 τ g0 t, ∀ y ∈ N.feasible, N.G1 g0 y ≤ N.G1 g0 x →
        ∑ ip, τ x ip * x ip ≤ 4 / 3 * ∑ ip, τ y ip * y ip) ∧
    (∀ A B C : E → ℝ, (∀ e, 0 ≤ A e) → (∀ e, 0 ≤ B e) → (∀ e, 0 < C e) →
      let τ : N.Flow → N.Flow := fun x ip =>
        ∑ e ∈ Finset.univ.filter (uses ip), A e * (1 + B e * (load x e / C e) ^ 4)
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ N.WE1 τ g0 t, ∀ y ∈ N.feasible, N.G1 g0 y ≤ N.G1 g0 x →
        ∑ ip, τ x ip * x ip ≤ 1 / (1 - 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) * ∑ ip, τ y ip * y ip) := by sorry

end CarbonPricingTraffic
