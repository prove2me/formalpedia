-- Prove2me | Theorems.hex_1a.hex_60.Thm_CarbonPricingTraffic_section_7_banking_two_period_example
-- name    : CarbonPricingTraffic.section_7_banking_two_period_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:48:52.533323+00:00
-- url     : https://prove2.me/theorems/1a60471d-5645-5b45-8602-ba7b90c71278
-- title:
--   Banking strictly beats an equal split of the cap: total potential $4/3 < 11/8$
-- statement:
--   This example shows that the efficiency gain from banking credits across periods can be strict. It supports the dynamic-traffic outlook of Section 7, and it is built from Pigou's network.
--
--   In each of two periods one unit of demand chooses between two roads:
--
--   - road $A$ has travel time $k\,x_A$ and requires one credit per traveller;
--   - road $B$ has travel time $1$ and requires no credit.
--
--   The congestion slope is $k=1$ in the off-peak period and $k=2$ in the peak period. The Beckmann potential of a period with slope $k$ is $\Phi_k(x)=\tfrac{k}{2}x_A^2+x_B$, and the credits used are $G(x)=x_A$.
--
--   1. **Equilibria.** For $k\ge1$ and every price $0\le t\le1$, an equilibrium $x\in WE_k(t)$ exists, and every such equilibrium has
--   $$x_A=\frac{1-t}{k}.$$
--   2. **Banking.** With an aggregate cap of $1$ credit for both periods together, the common price $t=\tfrac13$ clears the market: the off-peak period uses $\tfrac23$ credits, the peak period uses $\tfrac13$, and the total potential is
--   $$\Phi_1(x^1)+\Phi_2(x^2)=\tfrac43 .$$
--   3. **Equal split.** With a cap of $\tfrac12$ per period, the off-peak market clears at price $\tfrac12$ and the peak market at price $0$ (its unpriced emissions are already $\tfrac12$). The total potential is
--   $$\Phi_1(y^1)+\Phi_2(y^2)=\tfrac{11}{8}>\tfrac43 .$$
--
--   Separate period caps lead to unequal credit prices ($\tfrac12$ and $0$) and a strictly higher total cost. Banking equalizes the price at $\tfrac13$, which lies between them, and achieves the same total emissions more cheaply, consistent with the general banking efficiency theorem.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); Section 1.2, p. 8 (Pigou's network); Section 5.3, p. 33 (market equilibria)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Banking strictly beats an equal split of the cap: a two-period example** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40,
dynamic traffic; Pigou's network, Section 1.2, p. 8; market equilibria of Section 5.3, p. 33).
In each of two periods one unit of demand chooses between road `A` (travel time `k·x_A`, one credit
per traveller) and road `B` (travel time `1`, no credit), with slope `k = 1` in the off-peak and
`k = 2` in the peak period; `Φ_k(x) = k x_A² / 2 + x_B` is the Beckmann potential. Then
1. for `k ≥ 1` and `0 ≤ t ≤ 1`, `WE_k(t)` is nonempty and every equilibrium has `x_A = (1 − t)/k`;
2. banking an aggregate cap of `1` credit clears at the common price `t = 1/3`: emissions are
   `2/3 + 1/3 = 1` and the total potential is `4/3`;
3. splitting the cap equally (`1/2` per period) clears at the prices `1/2` (off-peak) and `0`
   (peak), with emissions `1/2` each and total potential `11/8 > 4/3`. -/
theorem section_7_banking_two_period_example :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : ℝ → N.Flow → N.Flow := fun k x ip =>
      if (ip.2 : Fin 2) = 0 then k * x ⟨(), 0⟩ else 1
    let g : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let Φ : ℝ → N.Flow → ℝ := fun k x => k * x ⟨(), 0⟩ ^ 2 / 2 + x ⟨(), 1⟩
    (∀ k t : ℝ, 1 ≤ k → 0 ≤ t → t ≤ 1 →
      (N.WE1 (τ k) g t).Nonempty ∧ ∀ x ∈ N.WE1 (τ k) g t, x ⟨(), 0⟩ = (1 - t) / k) ∧
    (∀ x₁ ∈ N.WE1 (τ 1) g (1 / 3), ∀ x₂ ∈ N.WE1 (τ 2) g (1 / 3),
      N.G1 g x₁ + N.G1 g x₂ = 1 ∧ Φ 1 x₁ + Φ 2 x₂ = 4 / 3) ∧
    (∀ y₁ ∈ N.WE1 (τ 1) g (1 / 2), ∀ y₂ ∈ N.WE1 (τ 2) g 0,
      N.G1 g y₁ = 1 / 2 ∧ N.G1 g y₂ = 1 / 2 ∧ Φ 1 y₁ + Φ 2 y₂ = 11 / 8) := by sorry

end CarbonPricingTraffic
