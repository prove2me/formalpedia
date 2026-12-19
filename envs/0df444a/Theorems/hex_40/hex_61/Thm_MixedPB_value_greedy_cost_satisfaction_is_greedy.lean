-- Prove2me | Theorems.hex_40.hex_61.Thm_MixedPB_value_greedy_cost_satisfaction_is_greedy
-- name    : MixedPB.value_greedy_cost_satisfaction_is_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:31:21.263987+00:00
-- url     : https://prove2.me/theorems/406109c4-565c-5c26-a7f2-e733bec09e74
-- title:
--   Value-for-money Greedy under cost satisfaction is Greedy
-- statement:
--   Under cost satisfaction, value-for-money Greedy is exactly the standard Greedy rule.
--
--   Let $I$ be a participatory budgeting instance, $B$ a budget, and $P_0$ a pre-selected set. Take cost satisfaction, $\mu(p) = c(p)$. Then for every set $P^*$,
--   $$
--   P^* \in \mathrm{ValueGreedy}_{\mu}(B, P_0) \iff P^* \in \mathrm{Greedy}(B, P_0),
--   $$
--   where $\mathrm{ValueGreedy}_\mu$ adds affordable projects of maximum value for money $v(p) = |N_p|\mu(p)/c(p)$, and $\mathrm{Greedy}$ adds affordable projects of maximum support $|N_p|$. Both rules break ties arbitrarily.
--
--   Section 7.2 of the paper extends the voting rules to general additive satisfaction functions, "with Greedy sequentially selecting the affordable project with highest value for money". This theorem confirms that the extension is conservative: for the cost satisfaction used throughout the rest of the paper, $v(p) = |N_p|$, so the generalized Greedy coincides with the original one.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 'General Satisfaction Functions' (generalized Greedy) and Section 2 (Greedy)

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem value_greedy_cost_satisfaction_is_greedy {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P) :
    IsValueGreedyOutcome I I.cost B P₀ Pstar ↔ IsGreedyOutcome I .standard B P₀ Pstar := by sorry

end MixedPB
