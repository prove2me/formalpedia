-- Prove2me | Theorems.hex_10.hex_00.Thm_CarbonPricingTraffic_example_4_1
-- name    : CarbonPricingTraffic.example_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:29.394334+00:00
-- url     : https://prove2.me/theorems/100054f6-ea56-5c17-aa95-796fa2037237
-- title:
--   Example 4.1: an implementable flow respecting $B>0$ that does not solve (P)
-- statement:
--   Consider the network of Figure 1: a single commodity of demand $1$ that can use two parallel edges $e_1,e_2$, and a single externality class with constant travel times and externalities
--   $$
--   \tau_{e_1}\equiv0,\quad g_{e_1}\equiv1,\qquad \tau_{e_2}\equiv1,\quad g_{e_2}\equiv0 .
--   $$
--   The potentials of $\tau$ and $g$ are the linear functions $\Phi(x)=\sum_e\tau_e x_e=x_{e_2}$ and $h(x)=\sum_e g_e x_e=x_{e_1}$. For a budget $B$, the program (P) is
--   $$
--   \min_{x\in F}\ \Phi(x)\quad\text{subject to}\quad h(x)\le B .
--   $$
--   Let $y$ be the flow that routes all demand over the low-externality edge $e_2$.
--
--   **Claim (Example 4.1).** The minimal feasible budget $B_{\min}=0$ is feasible. For every budget $B>0$:
--
--   1. $y$ is implementable: it is a Wardrop equilibrium for some price $\lambda\ge0$;
--   2. $y$ respects $B$, since $G(y)=0$;
--   3. $y$ does not solve (P) for $B$.
--
--   The example shows that when $B$ is not Pareto-minimal, implementable flows respecting $B$ need not be optimal for (P). The equivalence between implementability and (P) in Section 4 therefore needs Pareto-minimal budgets.
--
--   **Formalization Note.** The instance is built inline: one commodity (`Unit`) with path set `Fin 2`, where path $0$ is $e_1$ and path $1$ is $e_2$. The single class is `Inst.single g0`, and (P) is the platform's `IsOptimalP` with the linear potentials above.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.1 and Figure 1, p. 21

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Example 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Example 4.1 and Figure 1, p. 21). Two parallel edges `e₁, e₂` (the two paths of
a single commodity with demand 1), one externality class, `τ_{e₁} ≡ 0, g_{e₁} ≡ 1` and
`τ_{e₂} ≡ 1, g_{e₂} ≡ 0`. The minimal feasible budget is `0`; for every budget `B > 0` the flow `y`
using only `e₂` is implementable and respects `B`, but it does not solve the potential program (P)
`min Φ(x)` s.t. `h(x) ≤ B` over `F`, with the potentials `Φ(x) = ⟨τ, x⟩` of `τ` and
`h(x) = ⟨g, x⟩` of `g`. -/
theorem example_4_1 :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let y : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    N.BudgetFeasible (N.single g0) (fun _ => 0) ∧
      ∀ B : ℝ, 0 < B →
        N.FlowImplementable τ (N.single g0) y ∧ N.Respects (N.single g0) (fun _ => B) y ∧
          ¬ N.IsOptimalP (fun x => ∑ ip, τ x ip * x ip) (fun (_ : Unit) x => ∑ ip, g0 ip * x ip)
            (fun (_ : Unit) => B) y := by sorry

end CarbonPricingTraffic
