-- Prove2me | Theorems.hex_0f.hex_de.Thm_MixedPB_early_stopping_greedy_can_select_nothing_despite_affordable_consensus_project
-- name    : MixedPB.early_stopping_greedy_can_select_nothing_despite_affordable_consensus_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:47:15.827043+00:00
-- url     : https://prove2.me/theorems/0fdef85a-b83b-58d1-b3a7-0a3f9a87ae6e
-- title:
--   Early-stopping Greedy can select nothing although an affordable consensus project exists
-- statement:
--   The **early-stopping** variant of Greedy (p. 6 of the source) looks at the most-supported unselected project and stops as soon as that project is unaffordable. Unlike standard Greedy, it can therefore stop with an empty outcome even though an affordable project approved by every voter exists.
--
--   Precisely, there is an instance $I$ (with one voter and two projects) and a project $y$ such that
--
--   1. $y$ is approved by every voter ($N_y=N$) and $c(y)\le B$;
--   2. early-stopping Greedy with budget $B$, started from the empty set, can stop immediately with outcome $\emptyset$, so no voter is represented;
--   3. every outcome $T$ of **standard** Greedy with budget $B$ from the empty set represents every voter, $A_i\cap T\neq\emptyset$ for all $i\in N$.
--
--   So the full-representation guarantee that an affordable consensus project gives standard Greedy does not extend to the early-stopping variant.
--
--   **Formalization Note** The instance has one voter approving both projects, with costs $c(x)=2$, $c(y)=1$ and budget $B=1$. The runs are `GreedyRun` with variants `.earlyStopping` and `.standard`; item 2 is the existence of an early-stopping run from $\emptyset$ to $\emptyset$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, p. 3 (Greedy) and p. 6 (Greedy with early stopping); Definition 16 (fraction of represented voters).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem early_stopping_greedy_can_select_nothing_despite_affordable_consensus_project :
    ∃ (I : Instance 1 (Fin 2)) (y : Fin 2),
      supporters I y = Finset.univ ∧ I.cost y ≤ I.budget ∧
      GreedyRun I I.budget .earlyStopping ∅ ∅ ∧
      (∀ T, GreedyRun I I.budget .standard ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) := by sorry

end MixedPB
