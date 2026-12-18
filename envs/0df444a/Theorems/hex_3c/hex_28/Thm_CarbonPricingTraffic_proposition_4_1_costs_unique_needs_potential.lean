-- Prove2me | Theorems.hex_3c.hex_28.Thm_CarbonPricingTraffic_proposition_4_1_costs_unique_needs_potential
-- name    : CarbonPricingTraffic.proposition_4_1_costs_unique_needs_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:47:55.512348+00:00
-- url     : https://prove2.me/theorems/3c286e86-b76b-5a29-b015-66456ad002dd
-- title:
--   Monotone travel times without a potential: equilibrium travel time is not unique
-- statement:
--   Consider one commodity with demand $1$ and two paths, with travel times
--   $$\tau_0(x)=x_1,\qquad \tau_1(x)=1-x_0 .$$
--   The map $\tau$ is affine with linear part $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$, which is skew-symmetric. Hence
--
--   1. $\tau$ is continuous, and **monotone**: in fact $\langle\tau(u)-\tau(v),u-v\rangle=0$ for all flows $u,v$;
--   2. $\tau$ is nonnegative on the feasible set $F=\{x\ge0: x_0+x_1=1\}$;
--   3. **every** feasible flow is a Wardrop equilibrium, since $\tau_0=\tau_1$ on $F$;
--   4. the equilibria $x=(1,0)$ and $y=(0,1)$ have different total travel times:
--   $$\langle\tau(x),x\rangle=0,\qquad\langle\tau(y),y\rangle=1 .$$
--
--   After Corollary 3.2 the paper observes that for many classes the total travel time is unique among all equilibria, so the price of anarchy and the price of stability coincide. For travel times with a convex potential this holds, and even the whole cost vector is unique. This example shows that monotonicity alone does not suffice. A monotone cost map without a potential, here one with a skew-symmetric Jacobian, can have equilibria of different total travel time, so $\mathrm{PoA}>\mathrm{PoS}$ is possible.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, remark after Corollary 3.2, p. 17 (uniqueness of the equilibrium total travel time, PoA = PoS); sharpness example

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Uniqueness of equilibrium travel times needs a potential, not just monotonicity**
(sharpness example for the remark after Corollary 3.2 of Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 17, that the total travel time
is often unique among equilibria so that PoA and PoS collapse). One commodity with demand `1`
chooses between two paths with travel times `τ₀(x) = x₁` and `τ₁(x) = 1 − x₀` (an affine map with a
skew-symmetric linear part, hence monotone, but without a potential). These travel times are
continuous, monotone and nonnegative on `F`, every feasible flow is a Wardrop equilibrium, and the
equilibria `x = (1, 0)` and `y = (0, 1)` have total travel times `0` and `1`. -/
theorem proposition_4_1_costs_unique_needs_potential :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 1⟩ else 1 - x ⟨(), 0⟩
    let x : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let y : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    Continuous τ ∧ (∀ u v : N.Flow, ∑ ip, (τ u ip - τ v ip) * (u ip - v ip) = 0) ∧
      (∀ u ∈ N.feasible, ∀ ip, 0 ≤ τ u ip) ∧ (∀ u ∈ N.feasible, N.IsWardrop τ u) ∧
      N.IsWardrop τ x ∧ N.IsWardrop τ y ∧
      ∑ ip, τ x ip * x ip = 0 ∧ ∑ ip, τ y ip * y ip = 1 := by sorry

end CarbonPricingTraffic
