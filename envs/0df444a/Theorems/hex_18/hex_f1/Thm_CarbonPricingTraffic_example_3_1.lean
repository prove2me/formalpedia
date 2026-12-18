-- Prove2me | Theorems.hex_18.hex_f1.Thm_CarbonPricingTraffic_example_3_1
-- name    : CarbonPricingTraffic.example_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:32:59.485689+00:00
-- url     : https://prove2.me/theorems/18f11607-1d3a-5d90-bcd2-8cf8e8e2f330
-- title:
--   Example 3.1: a feasible but non-implementable budget
-- statement:
--   Consider a network with a single commodity of demand $1$ that can use two parallel edges $e_1,e_2$. The travel times are constant, $\tau_{e_1}(x)=0$ and $\tau_{e_2}(x)=1$. There is a single externality class with linear externality functions $g_{e_k}(x)=x_{e_k}$, so the total externality is
--   $$
--   G(x)=x_{e_1}^2+x_{e_2}^2 .
--   $$
--   For a price $\lambda\ge0$ the priced costs are $c^\lambda_{e_k}(x)=\tau_{e_k}+\lambda\,x_{e_k}$.
--
--   **Claim (Example 3.1).**
--
--   1. The budget $B=1/2$ is feasible: the flow $x^*=(1/2,1/2)$ respects it.
--   2. $x^*$ is the only feasible flow with $G(x)\le 1/2$.
--   3. $B=1/2$ is not implementable: no Wardrop equilibrium for any price $\lambda\ge0$ respects it.
--   4. Every strictly feasible budget $B$ (some feasible flow has $G(x)<B$) is implementable.
--
--   The example shows that for non-constant externalities a feasible budget need not be implementable, in contrast to constant externalities (Theorem 3.2). The equilibria $x_{e_1}=\frac{1+\lambda}{2\lambda}$ approach $x^*$ as $\lambda\to\infty$, so the minimal budget is only reached in the limit.
--
--   **Formalization Note.** The instance is built inline: one commodity (`Unit`) with path set `Fin 2`, where path $0$ is $e_1$ and path $1$ is $e_2$. Feasibility, implementability and strict feasibility are the platform's Definitions 2.2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 3.1, p. 11 (including the following remark that every strictly feasible budget is implementable)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Example 3.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Example 3.1, p. 11). Two parallel edges `e₁, e₂` (the two paths of a single
commodity with demand 1), travel times `τ_{e₁} = 0`, `τ_{e₂} = 1`, one externality class with linear
externalities `g_{e_k}(x) = x_{e_k}` (so `G(x) = x_{e₁}² + x_{e₂}²`). The budget `B = 1/2` is
feasible, the unique flow respecting it is `x* = (1/2, 1/2)`, and `B` is not implementable; yet every
strictly feasible budget is implementable. -/
theorem example_3_1 :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g : Unit → N.Flow → N.Flow := fun _ x => x
    N.BudgetFeasible g (fun _ => 1 / 2) ∧
      (∀ x ∈ N.feasible, N.Respects g (fun _ => 1 / 2) x → ∀ ip, x ip = 1 / 2) ∧
      ¬ N.BudgetImplementable τ g (fun _ => 1 / 2) ∧
      ∀ B : Unit → ℝ, N.StrictlyFeasible g B → N.BudgetImplementable τ g B := by sorry

end CarbonPricingTraffic
