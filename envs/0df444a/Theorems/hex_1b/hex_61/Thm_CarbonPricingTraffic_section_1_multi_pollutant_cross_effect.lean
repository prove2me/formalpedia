-- Prove2me | Theorems.hex_1b.hex_61.Thm_CarbonPricingTraffic_section_1_multi_pollutant_cross_effect
-- name    : CarbonPricingTraffic.section_1_multi_pollutant_cross_effect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:37:19.443131+00:00
-- url     : https://prove2.me/theorems/1b61d5b0-8e93-5306-92f5-122c0488bd9a
-- title:
--   Pricing one pollutant can increase another
-- statement:
--   Lemma 4.1 of the paper shows that, for a single externality class, a higher price never increases the total externality. With several pollutants priced separately (Section 1, p. 4), the multi-class version only controls the weighted sum $\sum_j\Delta\lambda_j\,\Delta G_j\le0$. This example shows that pricing one pollutant can indeed increase the emission of another, unpriced one, as when tighter NO$_x$ pricing shifts traffic toward vehicles or routes with higher CO$_2$ emissions.
--
--   One commodity with demand $1$ chooses between two routes with travel times equal to their own flows:
--
--   1. route $0$ has travel time $x_0$ and emits one unit of pollutant $0$ per unit of flow;
--   2. route $1$ has travel time $x_1$ and emits one unit of pollutant $1$ per unit of flow.
--
--   Only pollutant $1$ is priced: the price vector is $\lambda=(0,t)$ with $t\in[0,1]$, so the priced route costs are $x_0$ and $x_1+t$. The theorem states:
--
--   1. for every $t\in[0,1]$, the Wardrop equilibrium is unique:
--
--   $$
--   x_0=\frac{1+t}{2},\qquad x_1=\frac{1-t}{2};
--   $$
--
--   2. accordingly, the total emissions are $G_0=(1+t)/2$ and $G_1=(1-t)/2$.
--
--   Raising the price $t$ of pollutant $1$ lowers its emission but raises the emission of the unpriced pollutant $0$ one-for-one.
--
--
--   **Citation note.** The page reference in the Lean docstring is off; the correct reference is Lemma 4.1 (p. 25) of arXiv:2508.09280v2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 (pricing multiple pollutants); Lemma 4.1 (p. 25) and Remark 4.1 (p. 25)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pricing one pollutant can increase another** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, pricing multiple
pollutants; Lemma 4.1, p. 16, and Remark 4.1, p. 25, for several externality classes). One
commodity of demand `1` chooses between route `0` (travel time `x₀`, emitting one unit of
pollutant `0`) and route `1` (travel time `x₁`, emitting one unit of pollutant `1`). For the
price vector `(0, t)`, `t ∈ [0, 1]`, the Wardrop equilibrium is unique,
`x₀ = (1 + t)/2`, `x₁ = (1 − t)/2`; hence raising the price `t` of pollutant `1` lowers its
emission `(1 − t)/2` but raises the emission `(1 + t)/2` of the unpriced pollutant `0`. -/
theorem section_1_multi_pollutant_cross_effect :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : Fin 2 → N.Flow → N.Flow := fun j _ ip => if ip.2 = j then 1 else 0
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : N.Flow,
      x ∈ N.WE τ g (fun j => if j = 0 then 0 else t) ↔
        x ⟨(), 0⟩ = (1 + t) / 2 ∧ x ⟨(), 1⟩ = (1 - t) / 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x ∈ N.WE τ g (fun j => if j = 0 then 0 else t),
      Inst.totalExt g 0 x = (1 + t) / 2 ∧ Inst.totalExt g 1 x = (1 - t) / 2) := by sorry

end CarbonPricingTraffic
