-- Prove2me | Theorems.hex_21.hex_a8.Thm_MixedPB_greedy_then_greedy_cc_budget_jr
-- name    : MixedPB.greedy_then_greedy_cc_budget_jr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:51:13.754663+00:00
-- url     : https://prove2.me/theorems/21a83802-e4e0-514c-8bfe-bc8d3a061483
-- title:
--   Greedy + GreedyCC satisfies $(1-\alpha_G)$-budget JR
-- statement:
--   The mixed rule *Greedy followed by Greedy Chamberlin–Courant*, as set up in Section 6.4 of the paper, satisfies $(1-\alpha_G)$-budget JR up to any project.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$ ($|N|=n$), approval sets $A_i$, positive costs $c$, and budget $B$. Fix a greedy share $\alpha_G\ge0$ and either Greedy variant.
--
--   1. Let $P_0$ be any outcome of Greedy with budget $\alpha_G B$, started from the empty set.
--   2. Let $Q$ be any outcome of GreedyCC with total budget $B$, started from $P_0$.
--
--   Then for every nonempty group $N'\subseteq N$ of voters that are all unrepresented in $Q$ ($A_i\cap Q=\emptyset$ for $i\in N'$), and every project $p\notin Q$ approved by all members of $N'$,
--
--   $$
--   \frac{(1-\alpha_G)\,|N'|\,B}{n}\;<\;c(p).
--   $$
--
--   So no unrepresented group can afford a commonly approved project from its proportional share of the budget left after Greedy.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 (mixing Greedy with GreedyCC) and Appendix E (GreedyCC needs no adjustment for pre-selected projects); JR in the PB sense

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_then_greedy_cc_budget_jr {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (αG : ℝ) (hαG : 0 ≤ αG) (P₀ Q : Finset P)
    (hG : IsGreedyOutcome I v (αG * I.budget) ∅ P₀)
    (hQ : IsGreedyCCOutcome I I.budget P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
      ∀ p ∈ commonApproved I N' \ Q, (1 - αG) * (N'.card : ℝ) * I.budget / (n : ℝ) < I.cost p := by sorry

end MixedPB
