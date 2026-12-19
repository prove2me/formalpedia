-- Prove2me | Theorems.hex_10.hex_f5.Thm_MixedPB_greedy_share_can_improve_greedy_cc_proportionality
-- name    : MixedPB.greedy_share_can_improve_greedy_cc_proportionality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:41:34.053554+00:00
-- url     : https://prove2.me/theorems/10f509bc-7d6e-5e40-b0b1-3c47da02b842
-- title:
--   A Greedy share can improve the proportionality of GreedyCC
-- statement:
--   Giving part of the budget to Greedy can improve the proportionality of GreedyCC.
--
--   There is a participatory budgeting instance $I$ with budget $B = 1$ with the following three properties.
--
--   1. Every outcome $Q$ of pure GreedyCC (Appendix E) with budget $B$ from $\emptyset$ violates $\tfrac12$-budget EJR+ up to any project.
--   2. The mixed rule $[\mathrm{Greedy}, \mathrm{GreedyCC}]$ with rule budgets $[B/2, B]$ has an outcome.
--   3. Every outcome of $[\mathrm{Greedy}, \mathrm{GreedyCC}]$ with rule budgets $[B/2, B]$ satisfies $\alpha$-budget EJR+ up to any project for every $\alpha$. Here such an outcome is a $Q$ with $T \in \mathrm{Greedy}(B/2, \emptyset)$ and $Q \in \mathrm{GreedyCC}(B, T)$.
--
--   In the witness, one voter approves two projects of cost $1/4$. GreedyCC stops after funding one of them, because the voter is then represented. Greedy with half of the budget funds both.
--
--   This illustrates the paper's explanation (Section 6.4) of the empirical observation that, for GreedyCC, "proportionality increases as we allocate more budget to a purely utilitarian rule". GreedyCC "does not prioritize selecting projects that any particular voter approves of, beyond the first". Thus, allocating more of the budget to Greedy "might actually give these projects a higher chance of being selected, improving proportionality".
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' (explanation of the GreedyCC proportionality trend) and Appendix E (GreedyCC)

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB

theorem greedy_share_can_improve_greedy_cc_proportionality : ∃ (n : ℕ) (I : Instance n (Fin 2)),
    I.budget = 1 ∧
    (∀ Q, IsGreedyCCOutcome I I.budget ∅ Q → ¬ EJRPlus I (1 / 2) Q) ∧
    (∃ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T ∧ IsGreedyCCOutcome I I.budget T Q) ∧
    (∀ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T → IsGreedyCCOutcome I I.budget T Q →
      ∀ α, EJRPlus I α Q) := by sorry

end MixedPB
