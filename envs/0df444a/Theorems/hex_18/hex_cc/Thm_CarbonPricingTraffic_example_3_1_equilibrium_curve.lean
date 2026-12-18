-- Prove2me | Theorems.hex_18.hex_cc.Thm_CarbonPricingTraffic_example_3_1_equilibrium_curve
-- name    : CarbonPricingTraffic.example_3_1_equilibrium_curve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:07.835585+00:00
-- url     : https://prove2.me/theorems/18cc4be4-3695-5073-862b-987cc07c72ad
-- title:
--   Example 3.1: $x_{e_1}=\frac{1+\lambda}{2\lambda}$ and $G(x(\lambda))\to\frac12$
-- statement:
--   Consider the network of Example 3.1: a single commodity with demand $1$, two parallel edges $e_1,e_2$ with travel times $\tau_{e_1}\equiv0$ and $\tau_{e_2}\equiv1$, and one externality class with $g_{e}(x)=x_e$, so that $G(x)=x_{e_1}^2+x_{e_2}^2$. Let $\lambda\ge1$ be the externality price, so the path costs are $c^\lambda_{e_1}(x)=\lambda x_{e_1}$ and $c^\lambda_{e_2}(x)=1+\lambda x_{e_2}$. Then the flow
--   $$
--   x_{e_1}(\lambda)=\frac{1+\lambda}{2\lambda},\qquad x_{e_2}(\lambda)=\frac{\lambda-1}{2\lambda}
--   $$
--   is the unique Wardrop equilibrium for the price $\lambda$. Its total externality is
--   $$
--   G\bigl(x(\lambda)\bigr)=\frac12+\frac1{2\lambda^2},
--   $$
--   which converges to $\frac12$ as $\lambda\to\infty$.
--
--   The source derives this formula from the equality $\lambda x_{e_1}=1+\lambda x_{e_2}$ of the costs of the two used edges, together with $x_{e_1}+x_{e_2}=1$. It explains why the budget $B=\frac12$, which is feasible but not implementable, is approached in the limit, and why every strictly feasible budget is implementable in this network.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 3.1 and the paragraph after it, p. 11

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Equilibria in Example 3.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, p. 11). In the two-edge network of Example 3.1
(`τ_{e₁} = 0`, `τ_{e₂} = 1`, `g_e(x) = x_e`, demand `1`), for every price `λ ≥ 1` the unique
Wardrop equilibrium is `x_{e₁} = (1 + λ)/(2λ)`, `x_{e₂} = (λ - 1)/(2λ)`; its total externality is
`1/2 + 1/(2λ²)`, which tends to `1/2` as `λ → ∞`. -/
theorem example_3_1_equilibrium_curve :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g : Unit → N.Flow → N.Flow := fun _ x => x
    let xl : ℝ → N.Flow := fun t ip =>
      if (ip.2 : Fin 2) = 0 then (1 + t) / (2 * t) else (t - 1) / (2 * t)
    (∀ t : ℝ, 1 ≤ t → xl t ∈ N.WE τ g (fun _ => t) ∧ ∀ x ∈ N.WE τ g (fun _ => t), x = xl t) ∧
    (∀ t : ℝ, 1 ≤ t → Inst.totalExt g () (xl t) = 1 / 2 + 1 / (2 * t ^ 2)) ∧
    Filter.Tendsto (fun t => Inst.totalExt g () (xl t)) Filter.atTop (nhds (1 / 2)) := by sorry

end CarbonPricingTraffic
