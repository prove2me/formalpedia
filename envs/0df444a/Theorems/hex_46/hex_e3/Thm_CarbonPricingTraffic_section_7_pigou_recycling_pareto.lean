-- Prove2me | Theorems.hex_46.hex_e3.Thm_CarbonPricingTraffic_section_7_pigou_recycling_pareto
-- name    : CarbonPricingTraffic.section_7_pigou_recycling_pareto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:18:09.177915+00:00
-- url     : https://prove2.me/theorems/46e3d6ca-0893-5dda-86e9-9698eb0ebc3d
-- title:
--   Revenue recycling makes a carbon price a Pareto improvement on Pigou's network
-- statement:
--   Section 7 (p. 40) calls the distributional effects of pricing a natural next step. This theorem shows, on Pigou's classical network (cited in Section 1.2, p. 8), that the way carbon revenue is used decides whether a price helps anyone. Without recycling no traveller gains. With equal per-capita recycling every traveller gains.
--
--   **The network.** One commodity of demand $1$ chooses between two roads.
--
--   - Road $A$ has travel time $x_A$ and emits $1$ per traveller.
--   - Road $B$ has constant travel time $1$ and emits nothing.
--
--   The total emission of a flow is $G=x_A$, and its total travel time is $T=x_A^2+x_B$.
--
--   **Statement.** For every carbon price $0\le\lambda\le1$, the following hold.
--
--   1. A Wardrop equilibrium exists and is unique: $x_A=1-\lambda$ and $x_B=\lambda$.
--   2. Every road costs at least $1$, and every used road costs exactly $1$. So without recycling the price leaves every traveller's cost at $1$, its value at $\lambda=0$.
--   3. The total emission is $G=1-\lambda$. Suppose the revenue $\lambda G$ is returned as an equal lump sum. Then every traveller's net cost is
--   $$1-\lambda G=1-\lambda+\lambda^2,$$
--   which coincides with the total travel time $T$.
--   4. Every feasible flow has $T\ge\tfrac34$. This value is attained at $\lambda=\tfrac12$.
--
--   So for $0<\lambda<1$, carbon pricing with recycling is a strict Pareto improvement over no pricing: net cost $1-\lambda+\lambda^2<1$. At $\lambda=\frac12$ it implements the system optimum. Without recycling it is welfare-neutral for the travellers, and the efficiency gain accrues entirely to the collector of the revenue.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40 (distributional effects of pricing as a next step); Pigou [45], cited in Section 1.2, p. 8

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Revenue recycling turns a carbon price into a Pareto improvement on Pigou's network**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40: "distributional effects of pricing are natural next steps"; Pigou's example,
Section 1.2, p. 8). One commodity of demand `1` chooses between road `A` (travel time `x_A`,
emission `1` per traveller) and road `B` (travel time `1`, no emission). For every carbon price
`0 ≤ λ ≤ 1`:
1. the Wardrop equilibrium exists and is unique: `x_A = 1 − λ`, `x_B = λ`;
2. every path costs at least `1` and every used path costs exactly `1`, so without recycling the
   price leaves each traveller's cost unchanged;
3. total emission is `G = 1 − λ`, and with the revenue `λ G` returned per capita the net cost of every
   traveller is `1 − λ G = 1 − λ + λ²`, which equals the total travel time;
4. every feasible flow has total travel time at least `3/4`, attained at `λ = 1/2`. -/
theorem section_7_pigou_recycling_pareto :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 0⟩ else 1
    let g : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      (N.WE1 τ g lam).Nonempty ∧
      ∀ x ∈ N.WE1 τ g lam, x ⟨(), 0⟩ = 1 - lam ∧ x ⟨(), 1⟩ = lam ∧
        (∀ p : Fin 2, 1 ≤ τ x ⟨(), p⟩ + lam * g ⟨(), p⟩) ∧
        (∀ p : Fin 2, 0 < x ⟨(), p⟩ → τ x ⟨(), p⟩ + lam * g ⟨(), p⟩ = 1) ∧
        N.G1 g x = 1 - lam ∧ 1 - lam * N.G1 g x = 1 - lam + lam ^ 2 ∧ T x = 1 - lam + lam ^ 2) ∧
    (∀ y ∈ N.feasible, 3 / 4 ≤ T y) := by sorry

end CarbonPricingTraffic
