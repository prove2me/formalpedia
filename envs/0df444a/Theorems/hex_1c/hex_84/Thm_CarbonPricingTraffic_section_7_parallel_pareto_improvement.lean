-- Prove2me | Theorems.hex_1c.hex_84.Thm_CarbonPricingTraffic_section_7_parallel_pareto_improvement
-- name    : CarbonPricingTraffic.section_7_parallel_pareto_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:36:58.880344+00:00
-- url     : https://prove2.me/theorems/1c842ba1-2504-571f-8901-f523fa4d4ba9
-- title:
--   A carbon price can be a Pareto improvement on parallel roads with two vehicle classes
-- statement:
--   On parallel roads with a *single* class of travellers, [a carbon price can only raise the equilibrium cost](p2m:theorem/e6329392-40e3-5975-8290-ae25bc6d8ee3). This theorem shows that with two vehicle classes the opposite can happen, even on parallel roads: a carbon price can be a **Pareto improvement** in generalized cost, with nobody paying any charge. Section 1 of the paper allows such classes ("cars with combustion engines, EVs, and trucks"), and Section 7 raises the distributional effects of pricing as a natural next question.
--
--   **Instance.** Two parallel roads: $A$ with travel time $\ell_A$ (its load) and $B$ with constant travel time $1$. Two vehicle classes use them:
--
--   - *combustion cars*, demand $1$, emitting $1$ on road $A$ and $0$ on road $B$;
--   - *electric vehicles*, demand $\tfrac12$, emitting nothing.
--
--   **Theorem.**
--
--   1. *No price.* At $\lambda=0$, every Wardrop equilibrium has $\ell_A=1$, and every used path costs $1$. Both classes pay $1$, and the demand-weighted aggregate cost is $\tfrac32$.
--   2. *Price $\lambda\ge\tfrac12$.* Every Wardrop equilibrium sends all cars to road $B$ and all electric vehicles to road $A$. Cars pay $1$, electric vehicles pay $\tfrac12$, the emission is $0$, and the aggregate cost is
--   $$
--   1\cdot1+\tfrac12\cdot\tfrac12=\tfrac54<\tfrac32 .
--   $$
--   Such an equilibrium exists for every $\lambda\ge\tfrac12$.
--
--   The price drives the polluting cars off the congestible road, which they had been crowding up to the point of indifference. They lose nothing, because the alternative costs them the same. The clean vehicles then enjoy the decongested road. So the price improves the outcome for one class, harms no class, eliminates emissions and raises no revenue.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 (vehicle classes with different emission profiles) and Section 7, p. 40 (distributional effects of pricing)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A carbon price can be a Pareto improvement on parallel roads with two vehicle classes**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1, p. 4: vehicle classes with different emission profiles, and Section 7, p. 40:
"distributional effects of pricing"). Two parallel roads: `A` with travel time `ℓ_A` and `B` with
constant travel time `1`. Commodity `0` (combustion cars, demand `1`) emits `1` on `A` and `0` on
`B`; commodity `1` (electric vehicles, demand `1/2`) emits nothing.
1. At price `0`, every Wardrop equilibrium has `ℓ_A = 1`, and every used path costs `1`.
2. For every price `λ ≥ 1/2`, every Wardrop equilibrium sends all cars on `B` (cost `1`) and all
   electric vehicles on `A` (cost `1/2`), with zero emission; such an equilibrium exists.
Hence no traveller is worse off, electric vehicles are strictly better off, no carbon charge is paid,
and the demand-weighted aggregate cost falls from `3/2` to `5/4`. -/
theorem section_7_parallel_pareto_improvement :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun i => if i = 0 then 1 else 1 / 2, d_pos := fun i => by split_ifs <;> norm_num }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then x ⟨0, 0⟩ + x ⟨1, 0⟩ else 1
    let g : N.Path → ℝ := fun ip => if (ip.1 : Fin 2) = 0 ∧ (ip.2 : Fin 2) = 0 then 1 else 0
    (∀ x ∈ N.WE1 τ g 0, x ⟨0, 0⟩ + x ⟨1, 0⟩ = 1 ∧
      ∀ ip : N.Path, 0 < x ip → τ x ip + 0 * g ip = 1) ∧
    ∀ l : ℝ, 1 / 2 ≤ l →
      (∀ x ∈ N.WE1 τ g l, x ⟨0, 1⟩ = 1 ∧ x ⟨1, 0⟩ = 1 / 2 ∧
        τ x ⟨0, 1⟩ + l * g ⟨0, 1⟩ = 1 ∧ τ x ⟨1, 0⟩ + l * g ⟨1, 0⟩ = 1 / 2 ∧ N.G1 g x = 0 ∧
        N.d 0 * (τ x ⟨0, 1⟩ + l * g ⟨0, 1⟩) + N.d 1 * (τ x ⟨1, 0⟩ + l * g ⟨1, 0⟩) = 5 / 4) ∧
      (N.WE1 τ g l).Nonempty := by sorry

end CarbonPricingTraffic
