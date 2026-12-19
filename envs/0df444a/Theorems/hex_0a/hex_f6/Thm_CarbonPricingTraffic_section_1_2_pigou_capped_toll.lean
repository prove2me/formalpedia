-- Prove2me | Theorems.hex_0a.hex_f6.Thm_CarbonPricingTraffic_section_1_2_pigou_capped_toll
-- name    : CarbonPricingTraffic.section_1_2_pigou_capped_toll
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:23:10.864887+00:00
-- url     : https://prove2.me/theorems/0af6514e-bd29-5845-a33c-bdada18dc872
-- title:
--   Capped tolls in the Pigou network: best total travel time $3/4+\max(0,1/2-\kappa)^2$
-- statement:
--   This theorem quantifies how an upper bound on a toll limits its efficiency in Pigou's network, the basic example of the road-pricing literature that Section 1.2 of the paper traces back to Pigou and Knight. The restricted-toll problem with an upper bound on each toll is the one attributed there to Bonifaci et al. and Jelinek et al.
--
--   **Instance.** One commodity with demand $1$ chooses between a slow road with constant travel time $1$ and a fast road with travel time $x_1$, its own flow. A toll $\theta\ge0$ is charged on the fast road, so the costs are $1$ and $x_1+\theta$. The total travel time is $T(x)=x_0\cdot1+x_1\cdot x_1$; its minimum is $3/4$, at $x_1=1/2$.
--
--   **Theorem.**
--
--   1. For $0\le\theta\le1$, every Wardrop equilibrium has $x_1=1-\theta$ and
--   $$
--   T=\theta+(1-\theta)^2=\tfrac34+\bigl(\theta-\tfrac12\bigr)^2 .
--   $$
--   2. Let $\kappa\ge0$ be a toll cap. For every toll $\theta\in[0,\kappa]$, every Wardrop equilibrium satisfies
--   $$
--   T\ \ge\ \tfrac34+\Bigl(\max\bigl\{0,\tfrac12-\kappa\bigr\}\Bigr)^2,
--   $$
--   and the toll $\theta=\min\{\kappa,\tfrac12\}$ has an equilibrium attaining this bound.
--
--   So the system optimum is enforceable by a capped toll exactly when $\kappa\ge1/2$, the marginal-cost toll. Below that threshold, the best achievable total travel time exceeds the optimum by the square of the missing toll amount. This complements the [characterization of capped road tolls](p2m:theorem/0786e256-62f8-540a-b0a9-1624d6426928) with an explicit instance.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Pigou [45]; restricted tolls with edge-dependent upper bounds, Bonifaci et al. [7], Jelinek et al. [30])

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Capped tolls in the Pigou network** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8: Pigou's example and the
restricted-toll problem "with an edge-dependent upper bound on the toll" of Bonifaci et al. and
Jelinek et al.). One commodity with demand `1` chooses between a slow road (travel time `1`) and a
fast road (travel time `x_1`, the flow on it), and a toll `θ` is levied on the fast road. Then:
1. for `0 ≤ θ ≤ 1`, every Wardrop equilibrium has `x_1 = 1 - θ` and total travel time
   `T = θ + (1 - θ)²`;
2. for every toll cap `κ ≥ 0` and every `θ ∈ [0, κ]`, every Wardrop equilibrium satisfies
   `T ≥ 3/4 + (max(0, 1/2 - κ))²`, and this bound is attained by the toll `θ = min(κ, 1/2)`.
In particular the system optimum `3/4` is enforceable iff `κ ≥ 1/2`. -/
theorem section_1_2_pigou_capped_toll :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then 1 else x ⟨(), 1⟩
    let toll : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ x ∈ N.WE1 τ toll θ, x ⟨(), 1⟩ = 1 - θ ∧ T x = θ + (1 - θ) ^ 2) ∧
    ∀ κ, 0 ≤ κ →
      (∀ θ, 0 ≤ θ → θ ≤ κ → ∀ x ∈ N.WE1 τ toll θ, 3 / 4 + (max 0 (1 / 2 - κ)) ^ 2 ≤ T x) ∧
      ∃ x ∈ N.WE1 τ toll (min κ (1 / 2)), T x = 3 / 4 + (max 0 (1 / 2 - κ)) ^ 2 := by sorry

end CarbonPricingTraffic
