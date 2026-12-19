-- Prove2me | Theorems.hex_35.hex_9f.Thm_MixedPB_ex_post_min_share_le_intermediate
-- name    : MixedPB.ex_post_min_share_le_intermediate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:27.693105+00:00
-- url     : https://prove2.me/theorems/359f520c-70a1-5ffe-a5da-939debb9d861
-- title:
--   Ex-post increase never beats intermediate increase
-- statement:
--   The intermediate budget-increase variant gives at least as large a minimum voter budget share as the ex-post variant (Appendix D).
--
--   Let $I$ be a participatory-budgeting instance with total budget $B>0$ and $n\ge1$ voters. Let $P_0$ be the pre-selected projects, $\alpha$ the MES budget share, $\beta\ge 0$ the budget-increase step, and $x\in\mathbb N$ the number of steps. Fix stage-1 payments $(\pi_i)_{i\in N}$, and consider the two variants:
--
--   1. **Ex-post.** Let $b$ be a rebalanced profile for share $\alpha$ (a pre-allocation profile with payments $\pi$). Set $b^x_i=b_i+\frac{x\beta}{n}$ for every voter $i$.
--   2. **Intermediate.** Keep the same payments $\pi$ and rebalance at the increased share $\alpha^x=\alpha+\frac{x\beta}{B}$, obtaining voter budgets $b'$.
--
--   Let $s$ and $s'$ be the minimum voter budget shares (Definition 9) of $(\pi,b^x)$ and $(\pi,b')$. Then
--   $$
--   s\le s' .
--   $$
--
--   The ex-post profile spends exactly the increased amount $\alpha B+x\beta$ but distributes the increment uniformly. Rebalancing that same amount can only make the endowments more equal. This compares two of the three variants that Appendix D introduces before Proposition 9.
--
--   **Formalization Note** Uses `IsExPostIncrease`, `IsIntermediateIncrease` and `IncreasedShare` from `Def_MixedPB_BudgetIncrease`, and `IsMinimumVoterBudgetShare` (normalized by $B$).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix D (Budget Increase): the ex-ante, intermediate and ex-post variants listed before Proposition 9; Definitions 7 and 9; arXiv 2606.23320v2

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem ex_post_min_share_le_intermediate {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ) (hβ : 0 ≤ β)
    (π b bx b' : Fin n → ℝ) (s s' : ℝ)
    (hpost : IsExPostIncrease I P₀ α β x π b bx)
    (hint : IsIntermediateIncrease I P₀ α β x π b')
    (hs : IsMinimumVoterBudgetShare I π bx s)
    (hs' : IsMinimumVoterBudgetShare I π b' s') :
    s ≤ s' := by sorry

end MixedPB
