-- Prove2me | Theorems.hex_42.hex_8b.Thm_MixedPB_seq_phragmen_not_budget_monotone
-- name    : MixedPB.seq_phragmen_not_budget_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:21:24.258896+00:00
-- url     : https://prove2.me/theorems/428b0d72-f621-5ed9-aa82-e9af1cf38e81
-- title:
--   Sequential Phragmén is not budget-monotone
-- statement:
--   Sequential Phragmén is not budget-monotone: raising the budget can remove a project that was selected under the smaller budget, for every tie-breaking.
--
--   There are an instance $I$ (with $n$ voters and two projects), budgets $B_1\le B_2$, and an outcome $T$ of Sequential Phragmén with budget $B_1$ (started from $\emptyset$ with zero loads) such that no outcome $U$ of Sequential Phragmén with budget $B_2$ satisfies $T\subseteq U$.
--
--   A larger budget makes more projects affordable. A newly affordable project with many supporters can be bought earlier, at a smaller time, than the project the rule bought before, and it may then crowd that project out. The same phenomenon holds for standard Greedy (`standard_greedy_not_budget_monotone`). It is one reason why stage budgets in a mixed rule $[(R_1,B_1),(R_2,B_2),\dots]$ interact non-trivially.
--
--   **Formalization Note** Concretely, there are $3$ voters and projects $y$ (cost $3$, approved by everyone) and $x$ (cost $6/5$, approved by voter $1$), with $B_1=6/5$ and $B_2=3$. Under $B_1$ the outcome is $\{x\}$; under $B_2$ every outcome is $\{y\}$. The runs are `SeqPhragmenRun I B (fun _ => 0) ∅ ℓf T`, with the rule budget $B$ passed separately from `I.budget`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmén) and Section 3 (mixed rules with stage budgets); companion of standard_greedy_not_budget_monotone.

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_not_budget_monotone : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsSeqPhragmenOutcome I B₁ (fun _ => 0) ∅ T ∧
      ∀ U, IsSeqPhragmenOutcome I B₂ (fun _ => 0) ∅ U → ¬ T ⊆ U := by sorry

end MixedPB
