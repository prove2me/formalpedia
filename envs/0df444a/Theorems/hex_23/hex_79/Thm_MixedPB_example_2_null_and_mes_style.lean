-- Prove2me | Theorems.hex_23.hex_79.Thm_MixedPB_example_2_null_and_mes_style
-- name    : MixedPB.example_2_null_and_mes_style
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:39:27.970201+00:00
-- url     : https://prove2.me/theorems/23793949-121a-59cd-8bc9-8eedd7c30360
-- title:
--   Example 2: Null and MES-Style pre-allocations
-- statement:
--   **Example 2: the Null and MES-Style pre-allocations.**
--
--   Consider the instance of Example 2: four voters, budget $B=32$, projects $p_1,p_2,p_3$ with costs $18,6,9$, and approval sets
--
--   $$
--   A_1=\{p_1,p_3\},\quad A_2=\{p_1\},\quad A_3=\{p_1,p_2,p_3\},\quad A_4=\{p_2,p_3\}.
--   $$
--
--   MES gets $B_{\mathrm{MES}}=32$, the pre-selected set is $P_0=\{p_1,p_2\}$, and the available budget share is $\alpha=1/4$ (so $\alpha B=8$). Then:
--
--   1. **Null.** The payments $\pi=0$ are rebalanced to $b=(2,2,2,2)$, and the minimum voter budget share is $\alpha_{\text{Null}}=1/4$.
--   2. **MES-Style, order $[p_1,p_2]$.** Starting from budgets $B_{\mathrm{MES}}/n=8$, the supporters of $p_1$ pay $6$ each, after which voters $3$ and $4$ pay $2$ and $4$ for $p_2$. So $\pi=(6,6,8,4)$ is an MES-Style payment profile. It is rebalanced to $b=(2,2,0,4)$, with $\alpha_{\text{MES-Style}}=1$.
--   3. **MES-Style, order $[p_2,p_1]$.** Funding $p_2$ first gives $\pi=(\tfrac{13}2,\tfrac{13}2,8,3)$, rebalanced to $b=(\tfrac32,\tfrac32,0,5)$, again with minimum voter budget share $1$.
--
--   These are the numbers of the running Example 2 in Section 3 (Methods 1 and 2, Figure 2(b), 2(c)). Together with the Value-Based and Equal-Split shares $11/12$ and $23/24$, they illustrate the ordering $\alpha_{\text{Null}}\le\alpha_{\text{Value-Based}}\le\alpha_{\text{Equal-Split}}\le\alpha_{\text{MES-Style}}$ of Proposition 3.
--
--   **Formalization Note** Projects are `Fin 3` and voters are `Fin 4` (indices shifted down by one). The instance is fixed by hypotheses on an arbitrary `Instance 4 (Fin 3)`. `IsMESStylePayment` quantifies over processing orders, so each claimed profile is witnessed by an explicit run.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 3, Example 2 and Figure 2 (PDF pp. 7-8): Method 1 (Null: b_i = 2) and Method 2 (MES-Style: pi = (6,6,8,4), b = (2,2,0,4) for order [p1,p2]; pi = (6.5,6.5,8,3), b = (1.5,1.5,0,5) for the reverse order).

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem example_2_null_and_mes_style (I : Instance 4 (Fin 3)) (hB : I.budget = 32) (hc : I.cost = ![18, 6, 9])
    (hA : I.approvals = ![{0, 2}, {0}, {0, 1, 2}, {1, 2}]) :
    (IsNullPayment (fun _ : Fin 4 => (0 : ℝ)) ∧
      IsRebalanced I (1 / 4) (fun _ => 0) (fun _ => 2) ∧
      IsMinimumVoterBudgetShare I (fun _ => 0) (fun _ => 2) (1 / 4)) ∧
    (IsMESStylePayment I 32 {0, 1} ![6, 6, 8, 4] ∧
      IsRebalanced I (1 / 4) ![6, 6, 8, 4] ![2, 2, 0, 4] ∧
      IsMinimumVoterBudgetShare I ![6, 6, 8, 4] ![2, 2, 0, 4] 1) ∧
    (IsMESStylePayment I 32 {0, 1} ![13 / 2, 13 / 2, 8, 3] ∧
      IsRebalanced I (1 / 4) ![13 / 2, 13 / 2, 8, 3] ![3 / 2, 3 / 2, 0, 5] ∧
      IsMinimumVoterBudgetShare I ![13 / 2, 13 / 2, 8, 3] ![3 / 2, 3 / 2, 0, 5] 1) := by sorry

end MixedPB
