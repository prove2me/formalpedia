-- Prove2me | Theorems.hex_3a.hex_86.Thm_MixedPB_equal_cost_greedy_optimal_among_outcomes_containing_preselection
-- name    : MixedPB.equal_cost_greedy_optimal_among_outcomes_containing_preselection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:04:49.125354+00:00
-- url     : https://prove2.me/theorems/3a866aaa-236d-54ec-8cc4-97319e994bb3
-- title:
--   Equal costs: Greedy(B_G, P0) is welfare-optimal among outcomes containing P0
-- statement:
--   Let $I$ be a participatory budgeting instance in which **all projects have the same cost** $c$ (the general form of approval-based committee elections, before normalizing costs to $1$). With cost satisfaction, $uw(S)=c\sum_{p\in S}|N_p|$. Let $P_0$ be a pre-selected set, $B_{\mathrm G}$ any real budget, and $Q$ any outcome of $\mathrm{Greedy}(B_{\mathrm G},P_0)$ (either variant, any tie-breaking). Then
--   $$
--   uw(S)\le uw(Q)\qquad\text{for every } S\supseteq P_0 \text{ with } c(S)\le B_{\mathrm G}.
--   $$
--   So on equal-cost instances Greedy is exactly welfare-optimal among the budget-feasible outcomes that keep the pre-selected projects. The common cost need not be $1$ and the budget need not be a multiple of $c$.
--
--   **Formalization Note** The equal-cost hypothesis is `∀ p, I.cost p = c`; positivity of `c` follows from positivity of costs (and the claim is trivial when there are no projects).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.1 (Multiwinner Voting: all projects have the same cost, normalized to 1; Greedy selects an efficient outcome) and Section 2 (Greedy(B_G,P0)).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

namespace MixedPB

theorem equal_cost_greedy_optimal_among_outcomes_containing_preselection {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (c : ℝ) (hcost : ∀ p, I.cost p = c) (v : GreedyVariant) (B_G : ℝ)
    (P₀ Q : Finset P) (hQ : IsGreedyOutcome I v B_G P₀ Q) :
    ∀ S, P₀ ⊆ S → FeasibleAt I B_G S → welfare I S ≤ welfare I Q := by sorry

end MixedPB
