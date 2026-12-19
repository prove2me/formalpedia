-- Prove2me | Theorems.hex_19.hex_c3.Thm_MixedPB_intermediate_increase_min_share_strictly_increasing
-- name    : MixedPB.intermediate_increase_min_share_strictly_increasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:42:35.066561+00:00
-- url     : https://prove2.me/theorems/19c308a4-e1ee-5559-b4b0-649e240dae94
-- title:
--   Intermediate budget increase strictly raises the minimum share
-- statement:
--   In the intermediate budget-increase variant of Appendix D, every additional step strictly raises the minimum voter budget share.
--
--   Let $I$ be a participatory-budgeting instance with budget $B>0$. Let $P_0$ be the pre-selected projects, $\alpha\ge0$ the MES share, and $\beta>0$ the budget-increase step. Keep the stage-1 payments $\pi$ fixed. For $x<y$, let $b$ and $b'$ be the intermediate-variant voter budgets after $x$ and after $y$ steps, i.e. the rebalanced profiles at the shares $\alpha+\frac{x\beta}{B}$ and $\alpha+\frac{y\beta}{B}$. If $s$ and $s'$ are their minimum voter budget shares (Definition 9), then
--   $$
--   s<s' .
--   $$
--
--   This contrasts with the ex-ante variant, where the Value-Based payments are recomputed and the minimum share can drop. Because the payments are not recomputed here, the intermediate variant improves the minimum share monotonically. Proposition 9 shows that it nevertheless loses the proportionality guarantee of Theorem 2.
--
--   **Formalization Note** Uses `IsIntermediateIncrease` and `IncreasedShare` from `Def_MixedPB_BudgetIncrease`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix D (intermediate budget-increase variant) and Definitions 7, 9; arXiv 2606.23320v2

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem intermediate_increase_min_share_strictly_increasing {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (x y : ℕ)
    (hxy : x < y) (π b b' : Fin n → ℝ) (s s' : ℝ)
    (hb : IsIntermediateIncrease I P₀ α β x π b)
    (hb' : IsIntermediateIncrease I P₀ α β y π b')
    (hs : IsMinimumVoterBudgetShare I π b s) (hs' : IsMinimumVoterBudgetShare I π b' s') :
    s < s' := by sorry

end MixedPB
