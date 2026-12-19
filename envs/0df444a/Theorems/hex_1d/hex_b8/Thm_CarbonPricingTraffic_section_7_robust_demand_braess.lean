-- Prove2me | Theorems.hex_1d.hex_b8.Thm_CarbonPricingTraffic_section_7_robust_demand_braess
-- name    : CarbonPricingTraffic.section_7_robust_demand_braess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:22:13.05573+00:00
-- url     : https://prove2.me/theorems/1db8c15d-8cb5-5c39-b495-b689909c458b
-- title:
--   Braess network: equilibrium path flows need not grow with demand under carbon pricing
-- statement:
--   In path-separable networks, equilibrium path flows at a fixed carbon price grow with the demand. This is what makes a price certified at peak demand robust to demand uncertainty (`section_7_robust_demand_separable`). This example shows that the path-wise monotonicity genuinely needs path-separable costs: in Braess' network it fails.
--
--   Braess' network has nodes $s,v,w,t$ and edges
--
--   - $s\to v$ with travel time $x_{sv}$ (its load),
--   - $v\to t$ with travel time $1$,
--   - $s\to w$ with travel time $1$,
--   - $w\to t$ with travel time $x_{wt}$,
--   - $v\to w$ with travel time $0$.
--
--   The three $s$–$t$ paths are the upper path $P_0=s\,v\,t$, the lower path $P_1=s\,w\,t$ and the zigzag path $P_2=s\,v\,w\,t$, with loads $x_{sv}=x_0+x_2$ and $x_{wt}=x_1+x_2$. Each path's emission factor is its number of edges: $g_0=g_1=2$ and $g_2=3$. At the carbon price $\lambda=1/4$, the priced path costs are
--
--   $$
--   c_0=x_0+x_2+\tfrac32,\qquad c_1=x_1+x_2+\tfrac32,\qquad c_2=x_0+x_1+2x_2+\tfrac34 .
--   $$
--
--   The theorem states:
--
--   1. for demand $1/2$, an equilibrium exists, and every equilibrium routes all traffic over the zigzag path: $x_2=1/2$;
--   2. for the larger demand $2$, an equilibrium exists, and every equilibrium leaves the zigzag path empty: $y_2=0$.
--
--   So raising the demand strictly decreases the zigzag path flow in every equilibrium, and the path-wise monotonicity of the separable case fails.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: fixed demand, robustness to uncertain parameters; Example 6.1 / Figure 6 (Braess network), pp. 37-38

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Without path-separability, equilibrium path flows need not grow with demand** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40, fixed travel demand and robustness to uncertain parameters; Braess network,
Example 6.1 and Figure 6, pp. 37–38). In Braess' network with edges `s→v` (time `x`), `v→t`
(time `1`), `s→w` (time `1`), `w→t` (time `x`) and `v→w` (time `0`), the upper path `s v t`
(index `0`), the lower path `s w t` (index `1`) and the zigzag path `s v w t` (index `2`) have
emission factors `2, 2, 3` (their numbers of edges). At the carbon price `λ = 1/4`, every
equilibrium for demand `1/2` routes all `1/2` units over the zigzag path, while every equilibrium
for the larger demand `2` leaves the zigzag path empty; both equilibrium sets are nonempty. -/
theorem section_7_robust_demand_braess :
    let N₁ : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1 / 2, d_pos := fun _ => by norm_num }
    let N₂ : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => by norm_num }
    let τ : N₁.Flow → N₁.Flow := fun x ip =>
      if ip.2 = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if ip.2 = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
    let g0 : N₁.Path → ℝ := fun ip => if ip.2 = 2 then 3 else 2
    (N₁.WE1 τ g0 (1 / 4)).Nonempty ∧ (∀ x ∈ N₁.WE1 τ g0 (1 / 4), x ⟨(), 2⟩ = 1 / 2) ∧
    (N₂.WE1 τ g0 (1 / 4)).Nonempty ∧ (∀ y ∈ N₂.WE1 τ g0 (1 / 4), y ⟨(), 2⟩ = 0) := by sorry

end CarbonPricingTraffic
