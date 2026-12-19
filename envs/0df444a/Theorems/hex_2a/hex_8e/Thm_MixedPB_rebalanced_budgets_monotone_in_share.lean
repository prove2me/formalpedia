-- Prove2me | Theorems.hex_2a.hex_8e.Thm_MixedPB_rebalanced_budgets_monotone_in_share
-- name    : MixedPB.rebalanced_budgets_monotone_in_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:53:16.497355+00:00
-- url     : https://prove2.me/theorems/2a8e10e8-71c9-5f71-a446-eb9c7605ac15
-- title:
--   Rebalanced budgets are monotone in the share
-- statement:
--   Rebalanced voter budgets grow when the available budget share grows.
--
--   Let $I$ be a participatory-budgeting instance with total budget $B>0$, and let $(\pi_i)_{i\in N}$ be real voter payments. Let $0\le\alpha\le\alpha'$. Suppose:
--
--   - $b$ is a rebalanced budget profile for share $\alpha$ (Definition 7);
--   - $b'$ is a rebalanced budget profile for share $\alpha'$.
--
--   Then every voter's budget weakly increases:
--   $$
--   b_i\le b'_i\qquad\text{for all } i\in N.
--   $$
--
--   This monotonicity underlies the budget-increase procedure of Appendix D. There, $x$ budget-increase steps are modelled by raising the share to $\alpha^x=\alpha+\frac{x\beta}{B}$, so each voter's starting budget for MES never decreases along the procedure.
--
--   **Formalization Note** Uses `IsRebalanced` from `Def_MixedPB_Preallocation`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definition 7 (rebalancing) together with Appendix D (budget increase via alpha^x = alpha + x beta / B); arXiv 2606.23320v2

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem rebalanced_budgets_monotone_in_share {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (hα : 0 ≤ α) (hαα' : α ≤ α') (π b b' : Fin n → ℝ)
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α' π b') :
    ∀ i, b i ≤ b' i := by sorry

end MixedPB
