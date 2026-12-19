-- Prove2me | Theorems.hex_3e.hex_ef.Thm_CarbonPricingTraffic_lemma_4_1_multi_potential_not_monotone
-- name    : CarbonPricingTraffic.lemma_4_1_multi_potential_not_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:20:15.556282+00:00
-- url     : https://prove2.me/theorems/3eef9a42-a424-5e21-aac9-ebce2f01252a
-- title:
--   Several pollutants: componentwise price increases can lower the potential and travel time
-- statement:
--   For one pollutant, a higher carbon price never lowers the potential: Lemma 4.1 shows $\Phi(x_1) \le \Phi(x_2)$ for equilibria at prices $\lambda_1 < \lambda_2$, and Remark 4.1 gives the same along a scaled price vector. This example shows that the statement fails for componentwise increases of a price vector for several pollutants.
--
--   Consider one commodity with demand $1$ and two parallel paths with travel times
--   $$
--   \tau_0(x) = x_0, \qquad \tau_1(x) = x_1 .
--   $$
--   Their Beckmann potential is $\Phi(x) = \tfrac12 (x_0^2 + x_1^2)$. Path $j \in \{0,1\}$ emits only pollutant $j$, at rate $1$, so under a price vector $\lambda$ the path costs are $x_0 + \lambda_0$ and $x_1 + \lambda_1$. Compare the price vectors
--   $$
--   \lambda = (0, 1) \;\le\; \lambda' = (1, 1) \qquad \text{(componentwise)}.
--   $$
--   Then:
--
--   1. The equilibria are unique: $\mathrm{WE}(0,1) = \{(1,0)\}$ and $\mathrm{WE}(1,1) = \{(\tfrac12, \tfrac12)\}$.
--   2. The potential decreases, $\Phi$ goes from $\tfrac12$ to $\tfrac14$, and the total travel time $\sum_p \tau_p(x)\, x_p$ decreases from $1$ to $\tfrac12$.
--
--   Raising the price of pollutant $0$ from $0$ to $1$ removes the distortion created by the price on pollutant $1$, and congestion falls. With several pollutants, the travel-time cost of carbon pricing is therefore not monotone in the price vector. It is monotone only along rays $\alpha \lambda$, as in Remark 4.1, or for a single price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Lemma 4.1 (p. 25, Φ(x1) ≤ Φ(x2) for one pollutant) and Remark 4.1 (p. 25, scaled price vectors). Example: the componentwise analogue fails for two pollutants.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Several pollutants: raising prices componentwise can lower the potential and the total travel
time** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: Lemma 4.1, p. 25, which shows `Φ(x₁) ≤ Φ(x₂)` for one pollutant and prices
`λ₁ < λ₂`, and Remark 4.1, p. 25, which extends this to scaling a fixed price vector). Take one
commodity with demand `1` and two paths with travel times `τ_p(x) = x_p`, Beckmann potential
`Φ(x) = ½ ∑_p x_p²`, where path `j` emits only pollutant `j`, at rate `1`. For the price vectors
`(0, 1) ≤ (1, 1)` (componentwise):
1. `WE(0, 1) = {(1, 0)}` and `WE(1, 1) = {(1/2, 1/2)}`.
2. `Φ` drops from `1/2` to `1/4`, and the total travel time `∑_p τ_p(x) x_p` drops from `1` to `1/2`. -/
theorem lemma_4_1_multi_potential_not_monotone :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g0 : Fin 2 → N.Path → ℝ := fun j ip => if ip.2 = j then 1 else 0
    let Φ : N.Flow → ℝ := fun x => (1 / 2) * ∑ ip, x ip ^ 2
    let x₁ : N.Flow := fun ip => if ip.2 = 0 then 1 else 0
    let x₂ : N.Flow := fun _ => 1 / 2
    N.WE τ (Inst.constExt g0) ![0, 1] = {x₁} ∧ N.WE τ (Inst.constExt g0) ![1, 1] = {x₂} ∧
      Φ x₁ = 1 / 2 ∧ Φ x₂ = 1 / 4 ∧
      ∑ ip, τ x₁ ip * x₁ ip = 1 ∧ ∑ ip, τ x₂ ip * x₂ ip = 1 / 2 := by sorry

end CarbonPricingTraffic
