-- Prove2me | Theorems.hex_14.hex_29.Thm_MixedPB_min_share_equal_split_le_mes_style
-- name    : MixedPB.min_share_equal_split_le_mes_style
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:26:06.838863+00:00
-- url     : https://prove2.me/theorems/14298bc9-6eb9-5f6b-9b71-6cc0bb1a292f
-- title:
--   Proposition 3: alpha(Equal-Split) <= alpha(MES-Style)
-- statement:
--   **Equal-Split pre-allocation leaves a weakly smaller minimum voter budget share than MES-Style.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, budget $B>0$, project costs $c(p)>0$ and nonempty supporter sets $N_p$. Also fix pre-selected projects $P_0$, an available MES share $\alpha$, and an MES budget $B_{\text{MES}}$ with
--
--   $$
--   \alpha B + c(P_0)\le B_{\text{MES}}
--   $$
--
--   (in the paper, $\alpha B = B_{\text{MES}}-c(P_0)$).
--
--   - Under **Equal-Split**, voter $i$ pays $\pi^{\text{ES}}_i=\sum_{p\in P_0\cap A_i}c(p)/|N_p|$.
--   - Under **MES-Style**, the projects of $P_0$ are funded in any order as if selected by MES from initial budgets $B_{\text{MES}}/n$, with any unfunded remainder discarded. Voter $i$ pays $\pi^{\text{MS}}_i$ in total.
--
--   Let $b$ and $b'$ be rebalanced MES budget profiles (Definition 7) for $\pi^{\text{ES}}$ and $\pi^{\text{MS}}$ respectively, with the same share $\alpha$. Let $\alpha_{\text{Equal-Split}}$ and $\alpha_{\text{MES-Style}}$ be the resulting minimum voter budget shares (Definition 9). Then
--
--   $$
--   \alpha_{\text{Equal-Split}}\le\alpha_{\text{MES-Style}} .
--   $$
--
--   This is the third inequality in Proposition 3, $\alpha=\alpha_{\text{Null}}\le\alpha_{\text{Value-Based}}\le\alpha_{\text{Equal-Split}}\le\alpha_{\text{MES-Style}}$. It holds for every processing order of the MES-Style method.
--
--   **Formalization Note** Uses `IsEqualSplitPayment`, `IsMESStylePayment`, `IsRebalanced`, and `IsMinimumVoterBudgetShare` from the platform definitions. The budget relation is stated as an inequality, which includes the paper's equality.
-- source:
--   arXiv:2606.23320v2, Appendix A, proof of Proposition 3 (third bullet: alpha_Equal-Split <= alpha_MES-Style); Section 3 (alpha B = B_MES - c(P0)), Definitions 7 and 9

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB

/-- Proposition 3, third inequality: the minimum voter budget share of the Equal-Split method is
at most that of the MES-Style method (for any MES-Style processing order), provided the MES
budget covers the available budget and the pre-selected projects, `α B + c(P₀) ≤ B_MES`
(in the paper `α B = B_MES - c(P₀)`). -/
theorem min_share_equal_split_le_mes_style {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α B_MES : ℝ) (P₀ : Finset P)
    (hαB : α * I.budget + costSet I P₀ ≤ B_MES)
    (π π' b b' : Fin n → ℝ)
    (hES : IsEqualSplitPayment I P₀ π) (hMS : IsMESStylePayment I B_MES P₀ π')
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α π' b') (αES αMS : ℝ)
    (h : IsMinimumVoterBudgetShare I π b αES) (h' : IsMinimumVoterBudgetShare I π' b' αMS) :
    αES ≤ αMS := by sorry

end MixedPB
