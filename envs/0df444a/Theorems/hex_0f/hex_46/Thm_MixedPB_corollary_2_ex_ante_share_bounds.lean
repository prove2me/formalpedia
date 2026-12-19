-- Prove2me | Theorems.hex_0f.hex_46.Thm_MixedPB_corollary_2_ex_ante_share_bounds
-- name    : MixedPB.corollary_2_ex_ante_share_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:26:02.245999+00:00
-- url     : https://prove2.me/theorems/0f4640f3-469d-5eb1-afa4-e27812c16695
-- title:
--   Corollary 2: $\alpha+x\beta/B\le\alpha_{M+}\le(B_{MES}+x\beta)/B$
-- statement:
--   **Share bounds for MES with ex-ante budget increase (Corollary 2, second part).**
--
--   Let $I$ be a participatory-budgeting instance with budget $B>0$, let $P_0$ be the pre-selected projects, and let the MES budget be $B_{\mathrm{MES}}=c(P_0)+\alpha B$, so that $\alpha$ is the available budget share. Fix a budget increment $\beta$ and a number $x\in\mathbb N$ of increase steps. In the ex-ante variant the full pre-allocation (Definition 7) is rerun with the increased MES budget share
--
--   $$
--   \alpha_x=\alpha+\frac{x\beta}{B},
--   $$
--
--   producing feasible payments $\pi$ and a rebalanced budget profile $b$. Let $\alpha_{M+}$ be the minimum voter budget share of $(\pi,b)$ (Definition 9). Then
--
--   $$
--   \alpha+\frac{x\beta}{B}\ \le\ \alpha_{M+}\ \le\ \frac{B_{\mathrm{MES}}+x\beta}{B}.
--   $$
--
--   This is the inequality stated in Corollary 2 of Appendix D. It is Observation 2 applied to the increased MES budget $B_{\mathrm{MES}}+x\beta$.
--
--   **Formalization Note** The ex-ante profile is the platform definition `IsExAnteIncrease`, i.e. a pre-allocation profile at share `IncreasedShare I α β x` $=\alpha+x\beta/B$. No sign condition on $\beta$ is needed beyond the requirement $\alpha_x\ge0$ built into a pre-allocation profile.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Appendix D, Corollary 2 (PDF p. 31): "... and alpha + x beta / B <= alpha_M+ <= (B_MES + x beta)/B", ex-ante variant.

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

namespace MixedPB

theorem corollary_2_ex_ante_share_bounds {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (B_MES α β αPlus : ℝ) (x : ℕ)
    (π b : Fin n → ℝ) (hB : B_MES = costSet I P₀ + α * I.budget)
    (h : IsExAnteIncrease I P₀ α β x π b)
    (hα : IsMinimumVoterBudgetShare I π b αPlus) :
    IncreasedShare I α β x ≤ αPlus ∧ αPlus ≤ (B_MES + (x : ℝ) * β) / I.budget := by sorry

end MixedPB
