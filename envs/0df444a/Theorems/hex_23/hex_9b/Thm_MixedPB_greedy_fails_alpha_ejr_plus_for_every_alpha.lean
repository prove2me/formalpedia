-- Prove2me | Theorems.hex_23.hex_9b.Thm_MixedPB_greedy_fails_alpha_ejr_plus_for_every_alpha
-- name    : MixedPB.greedy_fails_alpha_ejr_plus_for_every_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:46.834189+00:00
-- url     : https://prove2.me/theorems/239b1787-3b83-5970-8b04-4eab7fdc20e0
-- title:
--   Greedy violates alpha-budget EJR+ for every alpha
-- statement:
--   Greedy can ignore a minority completely: for every $\alpha > 0$ there is an instance on which every outcome of Greedy (with the full budget) violates $\alpha$-budget EJR+ up to any project.
--
--   For every $\alpha > 0$ there is a participatory budgeting instance $I = (B, P, A, c)$ with the following two properties.
--
--   1. Standard Greedy with budget $B$ started from $\emptyset$ has at least one outcome.
--   2. No such outcome $Q$ satisfies $\alpha$-budget EJR+ up to any project. That is, some nonempty voter group $N'$ and some unselected project $p \in \bigcap_{i \in N'} A_i \setminus Q$ satisfy, for every $i \in N'$,
--   $$
--   c(A_i \cap Q) + c(p) \le \alpha \, \frac{|N'| B}{n}.
--   $$
--
--   In the construction, with $g = \lceil 1/\alpha \rceil$, there are $n = 2g + 1$ voters and budget $B = 2g + 1$, and all projects have unit cost. A minority of $g$ voters approves a single project $q$. The remaining $g + 1$ voters approve $2g + 1$ other projects, which exhaust the budget. Greedy always prefers the majority's projects, so the minority group, which is entitled to $\alpha g \ge 1$ units of budget, gets nothing.
--
--   This formalizes the paper's motivating remark (Introduction) that Greedy, while straightforward to implement and explain, "may fail to represent minority interests". In contrast, MES satisfies EJR+ up to any project. The violation holds for every positive $\alpha$, not just $\alpha = 1$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Introduction, paragraph 1 (Greedy 'may fail to represent minority interests'); EJR+ up to any project as in Definition 4 with alpha-budget variant Definition 3

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB

theorem greedy_fails_alpha_ejr_plus_for_every_alpha (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q → ¬ EJRPlus I α Q := by sorry

end MixedPB
