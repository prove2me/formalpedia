-- Prove2me | Theorems.hex_1f.hex_fe.Thm_MixedPB_early_stopping_greedy_split_is_early_stopping_greedy
-- name    : MixedPB.early_stopping_greedy_split_is_early_stopping_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:38:14.596071+00:00
-- url     : https://prove2.me/theorems/1ffe1d2e-e770-58ec-8f36-1ae7fce699db
-- title:
--   Two early-stopping Greedy stages equal one
-- statement:
--   Splitting the budget between two early-stopping Greedy stages does not change the outcome.
--
--   Let $I$ be a participatory budgeting instance and $B_1 \le B_2$ two budgets. Write $\mathrm{Greedy}^{\mathrm{ES}}(B, S)$ for the set of outcomes of Greedy with early stopping (arbitrary tie-breaking) started at $S$ with budget limit $B$. This rule repeatedly considers an unselected project with the largest number of supporters, adds it if it is affordable, and stops as soon as it is not. For every pre-selected set $P_0$ and every set $P^*$,
--   $$
--   P^* \in \mathrm{Greedy}^{\mathrm{ES}}(B_2, P_0) \iff \exists\, T \in \mathrm{Greedy}^{\mathrm{ES}}(B_1, P_0) \text{ with } P^* \in \mathrm{Greedy}^{\mathrm{ES}}(B_2, T).
--   $$
--
--   So the mixed rule $[\mathrm{Greedy}^{\mathrm{ES}}, \mathrm{Greedy}^{\mathrm{ES}}]$ with rule budgets $[B_1, B_2]$ has exactly the outcomes of $\mathrm{Greedy}^{\mathrm{ES}}$ with budget $B_2$. This is the early-stopping counterpart of the paper's remark that $[\mathrm{Greedy}^{\mathrm{ES}}, \mathrm{Greedy}]$ is identical to Greedy (`MixedPB.mixing_early_stopping_greedy_with_greedy_is_greedy`). Together the two show that a mixed rule built from Greedy stages behaves like a single Greedy stage whenever every stage except possibly the last stops early.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix 'Effects of Splitting the Budget', paragraph 'Mixing Greedy with Itself' (early-stopping variant of the remark); Greedy with early stopping as in Section 3

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem early_stopping_greedy_split_is_early_stopping_greedy {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (P₀ Pstar : Finset P) :
    IsGreedyOutcome I .earlyStopping B₂ P₀ Pstar ↔
      ∃ T, IsGreedyOutcome I .earlyStopping B₁ P₀ T ∧
        IsGreedyOutcome I .earlyStopping B₂ T Pstar := by sorry

end MixedPB
