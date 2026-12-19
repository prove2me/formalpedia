-- Prove2me | Theorems.hex_17.hex_0b.Thm_MixedPB_early_stopping_greedy_can_leave_budget_unspent
-- name    : MixedPB.early_stopping_greedy_can_leave_budget_unspent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:16:14.657734+00:00
-- url     : https://prove2.me/theorems/170b1d83-032f-5549-92ac-8c09ec89b96d
-- title:
--   Early-stopping Greedy can leave the whole budget unspent
-- statement:
--   Greedy with early stopping can leave the entire budget unspent, even when standard Greedy spends all of it.
--
--   There is a participatory budgeting instance $I$ with budget $B$ and two projects such that:
--
--   1. the only outcome of Greedy with early stopping from $\emptyset$ with budget $B$ is $\emptyset$;
--   2. standard Greedy from $\emptyset$ with budget $B$ has an outcome $S$ with $c(S) = B$.
--
--   In the witness, $B = 1$. The most supported project (two supporters) costs $2$, and another project (one supporter) costs $1$. Early-stopping Greedy considers the most supported project, finds it unaffordable, and stops immediately. Standard Greedy skips it and buys the cheaper project.
--
--   The paper introduces early stopping as "a non-exhaustive version of Greedy that iteratively selects the most approved projects until the next project to be added is not affordable" (Section 3). It is meant to be followed by further rules in a mixed rule, such as MES with a Greedy completion, which spend the remaining budget. This example shows that, on its own, the rule can spend nothing at all. Compare `MixedPB.greedy_early_stopping_below_standard` (early stopping never spends more than standard Greedy).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3 (Greedy with early stopping, PDF p. 6) and Appendix 'Effects of Splitting the Budget' (non-exhaustive version of Greedy)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem early_stopping_greedy_can_leave_budget_unspent : ∃ (n : ℕ) (I : Instance n (Fin 2)) (S : Finset (Fin 2)),
    (∀ E, IsGreedyOutcome I .earlyStopping I.budget ∅ E → E = ∅) ∧
    IsGreedyOutcome I .standard I.budget ∅ S ∧ costSet I S = I.budget := by sorry

end MixedPB
