-- Prove2me | Theorems.hex_32.hex_b2.Thm_MixedPB_voter_specific_value_based_maximizes_share_among_dominated
-- name    : MixedPB.voter_specific_value_based_maximizes_share_among_dominated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:20:17.749483+00:00
-- url     : https://prove2.me/theorems/32b2fec9-f10b-5e3c-966f-1ede097565ee
-- title:
--   Voter-specific Value-Based maximizes the share among dominated payment rules
-- statement:
--   Among all payment rules dominated by the voter-specific Value-Based prices, the voter-specific Value-Based method itself yields the largest minimum voter budget share.
--
--   Let $I$ be a participatory-budgeting instance with budget $B$, satisfaction values $\mu$, pre-selected projects $P_0$, and MES budget share $\alpha$. Let $v(q)=|N_q|\mu(q)/c(q)$, and fix voter thresholds $(w_i)_{i\in N}$. Compare two payment rules:
--
--   1. a dominated rule $x$, with $x_{iq}\le\dfrac{\mu(q)}{\max\{v(q),w_i\}}$ for all voters $i$ and projects $q$, and payments $\pi_i=\sum_{q\in P_0\cap A_i}x_{iq}$;
--   2. the voter-specific Value-Based rule, with payments $\pi^V_i=\sum_{q\in P_0\cap A_i}\dfrac{\mu(q)}{\max\{v(q),w_i\}}$.
--
--   Let $s$ and $s_V$ be the minimum voter budget shares (Definition 9) obtained by rebalancing (Definition 7) these two payment profiles. Then
--   $$
--   s\le s_V .
--   $$
--
--   With $w_i=v_i^*$, every dominated rule enjoys Strong EJR+ (and, under cost satisfaction, EJR+) with respect to its own minimum voter budget share. This lemma shows that the voter-specific Value-Based method gives the strongest of these guarantees, in the spirit of the optimality discussion of Appendix F.
--
--   **Formalization Note** Uses `IsRebalanced` and `IsMinimumVoterBudgetShare`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix C (voter-specific thresholds) and Appendix F (Is Value-Based optimal?), Definitions 7 and 9; arXiv 2606.23320v2

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem voter_specific_value_based_maximizes_share_among_dominated {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (α : ℝ) (pre : Finset P) (w : Fin n → ℝ)
    (x : Fin n → P → ℝ)
    (hx : ∀ i q, x i q ≤ μ q / max (projectValue I μ q) (w i))
    (b bV : Fin n → ℝ) (s sV : ℝ)
    (hb : IsRebalanced I α (fun i => ∑ q ∈ pre ∩ I.approvals i, x i q) b)
    (hbV : IsRebalanced I α
      (fun i => ∑ q ∈ pre ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) bV)
    (hs : IsMinimumVoterBudgetShare I (fun i => ∑ q ∈ pre ∩ I.approvals i, x i q) b s)
    (hsV : IsMinimumVoterBudgetShare I
      (fun i => ∑ q ∈ pre ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) bV sV) :
    s ≤ sV := by sorry

end MixedPB
