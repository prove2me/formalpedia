-- Prove2me | Theorems.hex_48.hex_30.Thm_MixedPB_min_share_null_le_value_based
-- name    : MixedPB.min_share_null_le_value_based
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:18:30.6179+00:00
-- url     : https://prove2.me/theorems/4830d657-b700-5f58-99cf-9c4564e082d3
-- title:
--   Proposition 3: alpha(Null) <= alpha(Value-Based)
-- statement:
--   **Null pre-allocation leaves a weakly smaller minimum voter budget share than Value-Based.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, budget $B>0$, project costs $c(p)>0$ and nonempty supporter sets $N_p$. Also fix pre-selected projects $P_0$, an available MES share $\alpha$, and positive satisfaction values $\mu(p)>0$.
--
--   - Under **Null**, every voter pays $\pi^{\text{Null}}_i=0$.
--   - Under **Value-Based**, with project value $v(p)=|N_p|\mu(p)/c(p)$ and threshold value $v^*$, voter $i$ pays $\pi^{\text{VB}}_i=\sum_{p\in P_0\cap A_i}\mu(p)/\max\{v(p),v^*\}$.
--
--   Let $b^{\text{Null}}$ and $b^{\text{VB}}$ be rebalanced MES budget profiles (Definition 7) for these payments, with the same share $\alpha$. Let $\alpha_{\text{Null}}$ and $\alpha_{\text{Value-Based}}$ be the resulting minimum voter budget shares (Definition 9). Then
--
--   $$
--   \alpha_{\text{Null}}\le\alpha_{\text{Value-Based}} .
--   $$
--
--   This is the first inequality in Proposition 3, $\alpha=\alpha_{\text{Null}}\le\alpha_{\text{Value-Based}}\le\alpha_{\text{Equal-Split}}\le\alpha_{\text{MES-Style}}$. It holds because $0=\pi^{\text{Null}}_i\le\pi^{\text{VB}}_i$ for every voter.
--
--   **Formalization Note** Uses `IsNullPayment`, `IsValueBasedPayment`, `IsRebalanced`, and `IsMinimumVoterBudgetShare` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix A, proof of Proposition 3 (first bullet: alpha_Null <= alpha_Value-Based); Definitions 7 and 9

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

/-- Proposition 3, first inequality: the minimum voter budget share of the Null method is at
most that of the Value-Based method. -/
theorem min_share_null_le_value_based {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES α : ℝ) (P₀ : Finset P)
    (π₀ π b₀ b : Fin n → ℝ) (vstar : ℝ)
    (hN : IsNullPayment π₀) (hVB : IsValueBasedPayment I μ B_MES P₀ π vstar)
    (hb₀ : IsRebalanced I α π₀ b₀) (hb : IsRebalanced I α π b) (αN αVB : ℝ)
    (h₀ : IsMinimumVoterBudgetShare I π₀ b₀ αN) (h : IsMinimumVoterBudgetShare I π b αVB) :
    αN ≤ αVB := by sorry

end MixedPB
