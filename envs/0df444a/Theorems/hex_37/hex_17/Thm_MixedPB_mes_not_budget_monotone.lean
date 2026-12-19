-- Prove2me | Theorems.hex_37.hex_17.Thm_MixedPB_mes_not_budget_monotone
-- name    : MixedPB.mes_not_budget_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:22:44.773667+00:00
-- url     : https://prove2.me/theorems/3717192d-32fc-56af-a4bd-7a8768280c99
-- title:
--   MES is not monotone in the voters' budgets
-- statement:
--   The Method of Equal Shares is not monotone in the voters' (equal) budgets. Giving every voter more money can remove a project that MES selects with less money, under every tie-breaking.
--
--   There are an instance $I$, per-voter budgets $0<b_1\le b_2$, and an outcome $T$ of MES with cost satisfaction, started from $\emptyset$ with every voter holding $b_1$, with the following properties.
--   1. MES started with every voter holding $b_2$ has at least one outcome.
--   2. No such outcome $U$ satisfies $T\subseteq U$.
--
--   When the voters are poor, a large group cannot afford its common project, and a single voter instead buys a cheap project. When the voters are richer, the group's project becomes purchasable at a lower price per unit of satisfaction, so MES buys it first. Its cost share then leaves the single voter unable to pay for the cheap project. Hence the outcome sets for $b_1$ and $b_2$ are incomparable.
--
--   This is relevant to MES with budget increase (Section 4 and Appendix D), which raises the voters' budgets step by step and keeps the last outcome that is feasible. Because outcomes for larger budgets need not extend those for smaller budgets, the procedure must recompute MES from scratch at each budget level.
--
--   **Formalization Note** The witness has $3$ voters, a project $y$ of cost $3$ approved by everyone, and a project $x$ of cost $1/2$ approved by voter $1$, with $b_1=3/5$ and $b_2=6/5$. With $b_1$ the only outcome is $\{x\}$; with $b_2$ every outcome is $\{y\}$. The budgets enter as the initial MES budget vector `fun _ => b`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 4 and Appendix D (MES with budget increase); MES as in Section 2.

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mes_not_budget_monotone : ∃ (n : ℕ) (I : Instance n (Fin 2)) (b₁ b₂ : ℝ) (T : Finset (Fin 2)),
    0 < b₁ ∧ b₁ ≤ b₂ ∧ IsCostMESOutcome I ∅ (fun _ => b₁) T ∧
      (∃ U, IsCostMESOutcome I ∅ (fun _ => b₂) U) ∧
      ∀ U, IsCostMESOutcome I ∅ (fun _ => b₂) U → ¬ T ⊆ U := by sorry

end MixedPB
