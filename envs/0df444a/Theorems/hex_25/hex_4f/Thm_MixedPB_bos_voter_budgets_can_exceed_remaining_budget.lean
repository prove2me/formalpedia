-- Prove2me | Theorems.hex_25.hex_4f.Thm_MixedPB_bos_voter_budgets_can_exceed_remaining_budget
-- name    : MixedPB.bos_voter_budgets_can_exceed_remaining_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:15:21.920085+00:00
-- url     : https://prove2.me/theorems/254f2d91-d92c-54a3-9f13-245a784d6352
-- title:
--   BOS: voter budgets can exceed the remaining budget
-- statement:
--   Under [adapted BOS](p2m:definition/67e20ec8-5a6f-5783-b8cf-bac283ac8c28), the remaining budget need not equal the sum of voter budgets, even when voters start from the standard equal split. This differs from MES, where the two always agree.
--
--   Consider the instance with $n=2$ voters, budget $B=4$, and a single project $p$ of cost $c(p)=3$ approved only by voter $1$. Start BOS from the standard budgets $b_1=b_2=B/2=2$ and no pre-selected projects.
--
--   Project $p$ is $(\alpha,\rho)$-affordable exactly when $\alpha\le 2/3$ and $\rho\ge1$, with $\rho/\alpha$ minimized at $(\alpha,\rho)=(2/3,1)$. BOS buys $p$ and charges voter $1$ its full share $\rho\,c(p)=3$. Voter $1$ only holds $2$, so their budget drops to $0$ and the overspent unit is discarded. The rule then stops, because no project is left. There is an outcome $P^*=\{p\}$ with final budgets $b^f$ such that:
--
--   1. the voter budgets left exceed the remaining budget:
--   $$
--   B-c(P^*)=1<2=\sum_i b^f_i;
--   $$
--   2. the voter budgets dropped by strictly less than the cost of the outcome:
--   $$
--   \sum_i b_i-\sum_i b^f_i=2<3=c(P^*)-c(\emptyset).
--   $$
--
--   So the inequality of [the BOS run invariants](p2m:theorem/c9fb32ba-988a-57ac-975e-b9c3bc6b33b1) can be strict.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E, paragraph 'Method of Equal Shares with Bounded Overspending' ('Note, that unlike for MES, the remaining budget does not have to match the sum of voter budgets'; 'If a voter is charged more than they have, their budget is set to zero and the remaining cost is discarded')

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

open MixedPB

namespace MixedPB

theorem bos_voter_budgets_can_exceed_remaining_budget :
    ∃ (I : Instance 2 (Fin 1)) (bf : Fin 2 → ℝ) (T : Finset (Fin 1)),
      IsBOSOutcome I I.budget (fun _ => I.budget / 2) ∅ T ∧
      BOSRun I I.budget (fun _ => I.budget / 2) ∅ bf T ∧
      I.budget - costSet I T < ∑ i, bf i ∧
      ∑ _i : Fin 2, I.budget / 2 - ∑ i, bf i < costSet I T - costSet I ∅ := by sorry

end MixedPB
