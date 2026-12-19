-- Prove2me | Theorems.hex_0e.hex_03.Thm_MixedPB_available_share_lt_value_based_share
-- name    : MixedPB.available_share_lt_value_based_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:59:01.261569+00:00
-- url     : https://prove2.me/theorems/0e03ee7f-3ad2-5713-a11a-2723f98d101f
-- title:
--   Strict gap $\alpha_{Null}<\alpha_{Value\text{-}Based}$ when $P_0\neq\emptyset$, $\alpha>0$
-- statement:
--   **$\alpha_{\text{Null}}<\alpha_{\text{Value-Based}}$ whenever $P_0\neq\emptyset$ and $\alpha>0$.**
--
--   Let $I$ be a participatory-budgeting instance with an additive satisfaction function $\mu>0$, let $P_0\neq\emptyset$ be the pre-selected projects, $v^*$ any threshold value, and $\alpha>0$ the available budget share. Let $\pi_i=\sum_{p\in A_i\cap P_0}\mu(p)/\max\{v(p),v^*\}$ be the Value-Based payments, $b$ the rebalanced budgets at share $\alpha$, and $\alpha_{\text{Value-Based}}=\min_i(\pi_i+b_i)\,n/B$ the minimum voter budget share. Then
--
--   $$
--   \alpha_{\text{Null}}=\alpha<\alpha_{\text{Value-Based}} .
--   $$
--
--   This is the remark after Proposition 3: "It is important to note that $\alpha_{\text{Null}}<\alpha_{\text{Value-Based}}$ whenever $P_0\neq\emptyset$". Proposition 3 itself gives only the weak inequality.
--
--   **Formalization Note** The hypothesis $\alpha>0$ is needed. If $\alpha=0$ then $b=0$, and if some voter approves no project of $P_0$, that voter's endowment is $0$, so $\alpha_{\text{Value-Based}}=0=\alpha_{\text{Null}}$. The identity $\alpha_{\text{Null}}=\alpha$ is the platform theorem `min_share_null_eq`.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 5, remark after Proposition 3, PDF p. 10: "It is important to note that alpha_Null < alpha_Value-Based whenever P0 != emptyset".

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem available_share_lt_value_based_share {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (hP₀ : P₀.Nonempty) (vstar : ℝ) (α : ℝ) (hα : 0 < α) (b : Fin n → ℝ)
    (hb : IsRebalanced I α (valueBasedPayment I μ P₀ vstar) b) (αV : ℝ)
    (hαV : IsMinimumVoterBudgetShare I (valueBasedPayment I μ P₀ vstar) b αV) :
    α < αV := by sorry

end MixedPB
