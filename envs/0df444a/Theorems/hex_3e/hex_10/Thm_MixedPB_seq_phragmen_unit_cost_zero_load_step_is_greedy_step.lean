-- Prove2me | Theorems.hex_3e.hex_10.Thm_MixedPB_seq_phragmen_unit_cost_zero_load_step_is_greedy_step
-- name    : MixedPB.seq_phragmen_unit_cost_zero_load_step_is_greedy_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:36:52.151596+00:00
-- url     : https://prove2.me/theorems/3e10ad85-5889-5bce-8f1c-a2d3354f5640
-- title:
--   With unit costs and zero loads, Sequential Phragmén steps are Greedy steps
-- statement:
--   With unit costs and zero loads, a step of Sequential Phragmén is exactly a step of standard Greedy.
--
--   Let $I$ be an instance in which every project costs $1$, let $B$ be a budget, and let $S$ be the set of already-selected projects, with every voter's load equal to $0$. For a project $p$, the following are equivalent.
--   1. Sequential Phragmén can select $p$ next: $p$ is affordable, and some time $t$ at which $p$ is fully earned precedes the full earning of every other affordable project.
--   2. Greedy can select $p$ next: $p$ is affordable, and
--   $$
--   |N_q|\le|N_p|\quad\text{for every affordable }q.
--   $$
--
--   In multiwinner elections (Section 7.1), Sequential Phragmén thus begins like approval voting: it selects a most-approved candidate. Equivalently, when every voter starts with zero load (for example after the Null pre-allocation with $P_0=\emptyset$), its first committee member is a Greedy choice. Later steps differ, because the loads of the paying voters no longer vanish.
--
--   **Formalization Note** The proof reduces to `seq_phragmen_zero_load_step_iff_value_greedy_step`. Loads are `fun _ => 0`, and the Greedy step is `MaxSupportAffordable I B S p`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmén), Section 2 (Greedy) and Section 7.1 (multiwinner).

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_unit_cost_zero_load_step_is_greedy_step {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hunit : ∀ p, I.cost p = 1) (B : ℝ) (S : Finset P) (p : P) :
    (AffordableAt I B S p ∧ ∃ t, phragmenEarned I (fun _ => 0) p t = I.cost p ∧
        ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I (fun _ => 0) q s < I.cost q) ↔
      MaxSupportAffordable I B S p := by sorry

end MixedPB
