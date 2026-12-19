-- Prove2me | Theorems.hex_1b.hex_88.Thm_MixedPB_greedy_budget_split_can_increase_proportionality
-- name    : MixedPB.greedy_budget_split_can_increase_proportionality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:07:08.86267+00:00
-- url     : https://prove2.me/theorems/1b886c07-8259-5ff0-b7ec-ab82d3f056af
-- title:
--   Splitting the Greedy budget can increase proportionality
-- statement:
--   Splitting the budget of Greedy into two stages can increase proportionality, even though neither stage looks at *who* approves the projects. This is a formal instance of the effect observed in Appendix G.4: "It seems surprising that the proportionality increases when splitting the budget of the Greedy rule into two parts. Merely forcing Greedy to pick cheaper projects ... seems to increase proportionality."
--
--   There is a PB instance $I$ with $3$ voters, $2$ projects, and budget $B=9$ such that:
--
--   1. Greedy with the full budget $B$ has an outcome, and every such outcome violates EJR+ up to any project;
--   2. the mixed rule $[\mathrm{Greedy},\mathrm{Greedy}]([B/2,B])$ has an outcome, and every such outcome satisfies EJR+ up to any project.
--
--   **The instance.** Project $p_0$ costs $7$ and is approved by voters $1,2$; project $p_1$ costs $3$ and is approved by voter $3$.
--
--   - Greedy with budget $9$ buys the more popular $p_0$, after which $p_1$ no longer fits ($7+3>9$). Voter $3$ alone certifies a violation with $p_1$: $0+3\le\frac{1\cdot9}{3}$.
--   - With budget $9/2$, Greedy cannot afford $p_0$ and buys $p_1$. The second stage cannot afford $p_0$ any more ($3+7>9$). In the outcome $\{p_1\}$, every group $N'\subseteq\{1,2\}$ satisfies the EJR+ bound for $p_0$, since $|N'|\cdot 3\le6<0+7$.
--
--   The price is utilitarian welfare, which drops from $14$ to $3$. Compare [the welfare loss of budget splitting](p2m:theorem/87895e41-c9ee-5c05-9276-4657f25c8803).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix G.4 'Effects of Splitting the Budget' (Figure 14b; 'It seems surprising that the proportionality increases when splitting the budget of the Greedy rule into two parts')

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

open MixedPB

namespace MixedPB

theorem greedy_budget_split_can_increase_proportionality : ∃ (I : Instance 3 (Fin 2)), I.budget = 9 ∧
    (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
    (∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q → ¬ EJRPlus I 1 Q) ∧
    (∃ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T ∧
      IsGreedyOutcome I .standard I.budget T Q) ∧
    (∀ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T →
      IsGreedyOutcome I .standard I.budget T Q → EJRPlus I 1 Q) := by sorry

end MixedPB
