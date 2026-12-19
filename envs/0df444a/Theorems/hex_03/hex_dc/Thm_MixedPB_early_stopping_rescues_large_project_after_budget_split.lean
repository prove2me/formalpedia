-- Prove2me | Theorems.hex_03.hex_dc.Thm_MixedPB_early_stopping_rescues_large_project_after_budget_split
-- name    : MixedPB.early_stopping_rescues_large_project_after_budget_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:06:56.841048+00:00
-- url     : https://prove2.me/theorems/03dc08d2-ae90-540c-917b-e269bab86542
-- title:
--   Early stopping rescues the large project lost by splitting the budget
-- statement:
--   Splitting the budget between two Greedy stages can lose a large, popular project. Using Greedy *with early stopping* as the first stage prevents this (Section 6.3 and Appendix G.4: "small instances tend to include projects that cost a large fraction of the total budget, and splitting the budget into two parts effectively prevents them from being selected ... Greedy with early stopping can help mitigate this problem").
--
--   There is a PB instance $I$ with $3$ voters, $2$ projects, and budget $B=10$ such that:
--
--   1. **Standard Greedy split loses welfare.** The mixed rule $[\mathrm{Greedy},\mathrm{Greedy}]([5,10])$ has an outcome $P^*$ whose utilitarian welfare is strictly below that of every outcome of Greedy run on the full budget $10$.
--   2. **Early stopping is well defined here.** The mixed rule $[\mathrm{Greedy}_{\mathrm{ES}},\mathrm{Greedy}]([5,10])$, with early-stopping Greedy as the first stage, has an outcome.
--   3. **Early stopping recovers full Greedy.** Every outcome $Q$ of $[\mathrm{Greedy}_{\mathrm{ES}},\mathrm{Greedy}]([5,10])$ is an outcome of Greedy with budget $10$, and has the same welfare as every such outcome.
--
--   **The instance.** Project $p_0$ costs $6$ and is approved by voters $1,2$; project $p_1$ costs $5$ and is approved by voter $3$.
--
--   - With budget $5$, standard Greedy cannot afford $p_0$ and buys $p_1$. The second stage then cannot afford $p_0$ either ($5+6>10$), so the welfare is $5$ instead of $12$.
--   - Early-stopping Greedy with budget $5$ sees that the most supported project $p_0$ is unaffordable and stops without selecting anything, leaving the whole budget to the second stage. That stage then selects $p_0$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.3 (end: 'small instances tend to include projects that cost a large fraction of the total budget, and splitting the budget into two parts effectively prevents them from being selected ... Greedy with early stopping can help mitigate this problem; see Section G.4')

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

open MixedPB

namespace MixedPB

theorem early_stopping_rescues_large_project_after_budget_split : ∃ (I : Instance 3 (Fin 2)), I.budget = 10 ∧
    (∃ T Pstar, IsGreedyOutcome I .standard 5 ∅ T ∧ IsGreedyOutcome I .standard 10 T Pstar ∧
      ∀ Q, IsGreedyOutcome I .standard 10 ∅ Q → welfare I Pstar < welfare I Q) ∧
    (∃ T Q, IsGreedyOutcome I .earlyStopping 5 ∅ T ∧ IsGreedyOutcome I .standard 10 T Q) ∧
    (∀ T Q, IsGreedyOutcome I .earlyStopping 5 ∅ T → IsGreedyOutcome I .standard 10 T Q →
      IsGreedyOutcome I .standard 10 ∅ Q ∧
        ∀ Q', IsGreedyOutcome I .standard 10 ∅ Q' → welfare I Q = welfare I Q') := by sorry

end MixedPB
