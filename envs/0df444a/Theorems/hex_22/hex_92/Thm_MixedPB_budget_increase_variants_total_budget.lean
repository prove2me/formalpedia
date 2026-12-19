-- Prove2me | Theorems.hex_22.hex_92.Thm_MixedPB_budget_increase_variants_total_budget
-- name    : MixedPB.budget_increase_variants_total_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:50:37.87848+00:00
-- url     : https://prove2.me/theorems/22929a30-b920-5798-8201-e442f932e66e
-- title:
--   MES budget increase: all three variants have total budget αB + xβ
-- statement:
--   The three generalizations of **MES with budget increase** in Appendix D all hand MES the same total budget. They differ only in how that budget is distributed among the voters.
--
--   Let $I$ be a participatory budgeting instance with budget $B>0$ and $n\ge 1$ voters, let $P_0$ be the set of pre-selected projects, let $\alpha$ be the MES budget share, and let $\beta\ge 0$ be the budget increment. After $x\in\mathbb N$ increase steps, consider the three variants:
--
--   1. **Ex-ante.** Run the pre-allocation method with MES budget share $\alpha_x=\alpha+x\beta/B$, giving voter budgets $(b^x_i)_{i\in N}$.
--   2. **Intermediate.** Keep the stage-(1) payments $(\pi_i)$ and rebalance with total $B_x=\alpha B+x\beta$.
--   3. **Ex-post.** Compute $(b_i)$ as in Definition 7, then set $b^x_i=b_i+x\beta/n$.
--
--   In each variant the resulting voter budgets are nonnegative and satisfy
--
--   $$
--   \sum_{i\in N} b^x_i=\alpha B+x\beta .
--   $$
--
--   So every variant hands MES exactly the increased budget $B_{\mathrm{MES}}+x\beta$. Proposition 9 nevertheless shows that only the ex-ante variant keeps the Value-Based proportionality guarantee. The difference between the variants therefore lies entirely in the distribution of the budget, not in its amount.
--
--   **Formalization Note** The variants are the predicates `IsExAnteIncrease`, `IsIntermediateIncrease` and `IsExPostIncrease` of the definition module `Def_MixedPB_BudgetIncrease`. The hypothesis $\beta\ge 0$ is used only for nonnegativity in the ex-post variant.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix D, PDF pp. 31-32 (ex-ante, intermediate and ex-post variants of MES with budget increase)

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

namespace MixedPB

theorem budget_increase_variants_total_budget {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (hβ : 0 ≤ β) (x : ℕ) :
    (∀ π b, IsExAnteIncrease I P₀ α β x π b →
      (∀ i, 0 ≤ b i) ∧ ∑ i, b i = α * I.budget + x * β) ∧
    (∀ π b, IsIntermediateIncrease I P₀ α β x π b →
      (∀ i, 0 ≤ b i) ∧ ∑ i, b i = α * I.budget + x * β) ∧
    (∀ π b bx, IsExPostIncrease I P₀ α β x π b bx →
      (∀ i, 0 ≤ bx i) ∧ ∑ i, bx i = α * I.budget + x * β) := by sorry

end MixedPB
