-- Prove2me | Theorems.hex_3c.hex_1f.Thm_MixedPB_mixed_run_exists_unique
-- name    : MixedPB.mixed_run_exists_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:02:43.230673+00:00
-- url     : https://prove2.me/theorems/3c1f819f-58a4-5ab6-be83-44bde5ccecfa
-- title:
--   Mixed rule executions exist exactly for matching schedules and are unique
-- statement:
--   Let $\mathcal M=[R_1,\dots,R_k]$ be a list of voting rules, each a function that maps an instance, a rule budget and a set of already selected projects to an outcome, and let $(B_1,\dots,B_m)$ be a list of rule budgets. Executing the mixed rule on an instance $I$ from a pre-selected set $P_0$ means computing $P^{(j)}=R_j(I,B_j,P^{(j-1)})$ for $j=1,\dots,k$, starting from $P^{(0)}=P_0$ (Definition 4). Then:
--
--   1. an execution exists if and only if the two lists have the same length, $k=m$;
--   2. the outcome of an execution is unique: any two executions from the same $P_0$ end in the same set $P^*$.
--
--   So a mixed rule with a matching budget schedule is a well-defined function of the instance and the pre-selected set. This is the basic well-definedness fact behind statements such as "the outcome of $\mathcal M$ satisfies …".
--
--   **Formalization Note** Executions are the run relation `MixedRun I rules budgets P₀ Pstar`; constituent rules are functions of type `VotingRule n P` (so tie-breaking is fixed inside each rule).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3, Definition 4 (mixed voting rule M = [R_k] applied to (I, [B_k], P0)).

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

namespace MixedPB

theorem mixed_run_exists_unique {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ) (P₀ : Finset P) :
    (rules.length = budgets.length ↔ ∃ Pstar, MixedRun I rules budgets P₀ Pstar) ∧
    ∀ Pstar Pstar', MixedRun I rules budgets P₀ Pstar →
      MixedRun I rules budgets P₀ Pstar' → Pstar = Pstar' := by sorry

end MixedPB
