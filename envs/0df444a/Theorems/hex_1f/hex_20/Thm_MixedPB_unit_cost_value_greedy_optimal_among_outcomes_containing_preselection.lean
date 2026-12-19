-- Prove2me | Theorems.hex_1f.hex_20.Thm_MixedPB_unit_cost_value_greedy_optimal_among_outcomes_containing_preselection
-- name    : MixedPB.unit_cost_value_greedy_optimal_among_outcomes_containing_preselection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:33:21.722481+00:00
-- url     : https://prove2.me/theorems/1f2066c9-99ce-560b-ad49-ed9a1006fb80
-- title:
--   Unit costs: Value-Greedy is optimal among outcomes containing P0 for every satisfaction function
-- statement:
--   Let $I$ be a participatory budgeting instance in which **every project has unit cost**, $c(p)=1$ (approval-based multiwinner voting, Section 7.1), and let $\mu$ be an additive, shared satisfaction function with $\mu(p)\ge0$ for all $p$ (Section 7.2). The welfare of an outcome is $uw_\mu(S)=\sum_{i\in N}\mu_i(S)=\sum_{p\in S}|N_p|\,\mu(p)$. Let $P_0$ be a pre-selected set, let $B_{\mathrm G}$ be any real budget, and let $Q$ be any outcome of Value-Greedy from $P_0$ at budget $B_{\mathrm G}$ (any tie-breaking). Then
--   $$
--   uw_\mu(S)\le uw_\mu(Q)\qquad\text{for every } S\supseteq P_0 \text{ with } |S|\le B_{\mathrm G}.
--   $$
--
--   With unit costs, Value-Greedy is therefore **exactly optimal**, for every nonnegative satisfaction function, among the budget-feasible outcomes that keep the pre-selected projects. This generalizes the cost-satisfaction statement to arbitrary satisfaction functions.
--
--   **Formalization Note** Unit costs are `∀ p, I.cost p = 1`; welfare is `∑ i, voterSatisfaction I μ i S`; outcomes are `IsValueGreedyOutcome I μ B_G P₀ Q`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.1 (Multiwinner Voting: unit costs) and Section 7.2 (General Satisfaction Functions: Greedy by value for money).

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem unit_cost_value_greedy_optimal_among_outcomes_containing_preselection {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hunit : ∀ p, I.cost p = 1) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (B_G : ℝ) (P₀ Q : Finset P) (hQ : IsValueGreedyOutcome I μ B_G P₀ Q) :
    ∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
      ∑ i, voterSatisfaction I μ i S ≤ ∑ i, voterSatisfaction I μ i Q := by sorry

end MixedPB
