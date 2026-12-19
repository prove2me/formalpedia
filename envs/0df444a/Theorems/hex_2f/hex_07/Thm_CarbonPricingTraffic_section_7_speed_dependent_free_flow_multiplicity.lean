-- Prove2me | Theorems.hex_2f.hex_07.Thm_CarbonPricingTraffic_section_7_speed_dependent_free_flow_multiplicity
-- name    : CarbonPricingTraffic.section_7_speed_dependent_free_flow_multiplicity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:14:45.206115+00:00
-- url     : https://prove2.me/theorems/2f0759fc-6aec-5acc-81c5-97a31f8e1178
-- title:
--   Free-flow speed-dependent emissions: a carbon price can create multiple equilibria
-- statement:
--   Section 7 of the paper proposes speed-dependent emission functions and calls for pricing rules that are robust to equilibrium selection. This example shows that the two issues interact. On the free-flow branch of the usual U-shaped emission curves, where emissions per kilometre rise with speed, a carbon price can destroy uniqueness of equilibrium, even when travel times are strictly increasing.
--
--   One commodity with demand $1$ chooses between two identical parallel routes $p\in\{A,B\}$. Each route has length $\ell_p=1$ and travel time $\tau_p(x)=1+x_p$. The emission rate per unit distance is $e(v)=v$, increasing in the speed $v$. The speed on route $p$ is $\ell_p/\tau_p(x)$, so
--
--   $$
--   g_p(x)=\ell_p\,e\!\left(\frac{\ell_p}{\tau_p(x)}\right)=\frac{1}{1+x_p},
--   \qquad
--   c^\lambda_p(x)=1+x_p+\frac{\lambda}{1+x_p}.
--   $$
--
--   The theorem states:
--
--   1. at $\lambda=0$, the unique Wardrop equilibrium is the even split $x_A=x_B=1/2$;
--   2. at $\lambda=3$, the Wardrop equilibria are exactly the even split and the two corner flows $(x_A,x_B)=(1,0)$ and $(0,1)$;
--   3. the equilibrium set $\mathrm{WE}(3)$ is not convex;
--   4. the total emission $G(x)=\sum_p g_p(x)\,x_p$ depends on which equilibrium is selected: it is $2/3$ at the even split and $1/2$ at either corner.
--
--   Congestion lowers the speed and with it the emission charge. Concentrating traffic on one route therefore becomes self-reinforcing once the price is high enough. Compare the congested regime, where emissions per kilometre fall with speed: there the priced game stays monotone and the equilibrium is unique (`section_7_speed_dependent_congested_regime`).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: speed-dependent emission functions; pricing rules robust to equilibrium selection

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Free-flow speed-dependent emissions: a carbon price can create multiple equilibria**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40, speed-dependent emission functions and pricing rules
robust to equilibrium selection). Two identical parallel routes, demand `1`, travel time
`τ_p(x) = 1 + x_p`, length `ℓ_p = 1`, and an emission rate per unit distance `e(v) = v` that
increases with the speed `v` (the free-flow branch of U-shaped emission curves), so that
`g_p(x) = ℓ_p e(ℓ_p / τ_p(x)) = 1 / (1 + x_p)`. Then
1. without a price the equilibrium is unique: the even split;
2. at the carbon price `λ = 3` there are exactly three equilibria: the even split and the two
   flows that put all traffic on one route;
3. the equilibrium set at `λ = 3` is not convex;
4. the total emission depends on the selected equilibrium: `2/3` at the even split and `1/2` at
   either corner. -/
theorem section_7_speed_dependent_free_flow_multiplicity :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => 1 + x ip
    let ℓ : N.Path → ℝ := fun _ => 1
    let e : ℝ → ℝ := fun v => v
    let g : Unit → N.Flow → N.Flow := fun _ x ip => ℓ ip * e (ℓ ip / τ x ip)
    (∀ x : N.Flow, x ∈ N.WE τ g (fun _ => 0) ↔ x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2) ∧
    (∀ x : N.Flow, x ∈ N.WE τ g (fun _ => 3) ↔
      (x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2) ∨ (x ⟨(), 0⟩ = 1 ∧ x ⟨(), 1⟩ = 0) ∨
        (x ⟨(), 0⟩ = 0 ∧ x ⟨(), 1⟩ = 1)) ∧
    ¬ Convex ℝ (N.WE τ g (fun _ => 3)) ∧
    (∀ x ∈ N.WE τ g (fun _ => 3), x ⟨(), 0⟩ = 1 / 2 → N.totalExt g () x = 2 / 3) ∧
    (∀ x ∈ N.WE τ g (fun _ => 3), x ⟨(), 0⟩ ≠ 1 / 2 → N.totalExt g () x = 1 / 2) := by sorry

end CarbonPricingTraffic
