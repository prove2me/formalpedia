-- Prove2me | Theorems.hex_29.hex_05.Thm_MixedPB_greedy_cc_unit_cost_first_choice_is_greedy_choice
-- name    : MixedPB.greedy_cc_unit_cost_first_choice_is_greedy_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:35:19.981506+00:00
-- url     : https://prove2.me/theorems/29051826-b059-5549-9883-0dbbbb98e03b
-- title:
--   With unit costs, Greedy-CC and Greedy have the same first choices
-- statement:
--   With unit costs, the first choice of Greedy Chamberlin–Courant is exactly a first choice of standard Greedy.
--
--   Let $I$ be an instance in which every project costs $1$, let $B$ be a budget, and let $p$ be a project. Then $p$ is a valid first Greedy-CC choice from $\emptyset$ (an affordable project maximizing the score $|N_q|/c(q)$, with every voter unrepresented) if and only if $p$ is a valid first Greedy choice. That is, $p$ is affordable and has the largest number of supporters among the affordable projects:
--   $$
--   |N_q|\le|N_p|\quad\text{for every affordable }q.
--   $$
--
--   In multiwinner elections (Section 7.1), the two rules therefore start identically, with the most-approved candidate. They diverge from the second step on, when Greedy-CC discounts voters who are already represented.
--
--   **Formalization Note** Unit costs are `∀ p, I.cost p = 1`, and the Greedy choice is `MaxSupportAffordable I B ∅ p`. The proof reduces to `greedy_cc_unrepresented_step_iff_value_greedy_step`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant), Section 2 (Greedy) and Section 7.1 (multiwinner).

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_unit_cost_first_choice_is_greedy_choice {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hunit : ∀ p, I.cost p = 1) (B : ℝ) (p : P) :
    (AffordableAt I B ∅ p ∧
        ∀ q, AffordableAt I B ∅ q → greedyCCScore I ∅ q ≤ greedyCCScore I ∅ p) ↔
      MaxSupportAffordable I B ∅ p := by sorry

end MixedPB
