-- Prove2me | Theorems.hex_45.hex_45.Thm_MixedPB_min_share_null_eq
-- name    : MixedPB.min_share_null_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:10:57.705493+00:00
-- url     : https://prove2.me/theorems/45454529-55ed-50b3-a8e8-90abcfee9934
-- title:
--   Null pre-allocation: minimum voter budget share equals alpha
-- statement:
--   **Under Null pre-allocation the minimum voter budget share is $\alpha$.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$ and total budget $B>0$, and an available MES budget share $\alpha\ge0$. Under the Null pre-allocation method, no voter pays anything in stage 1: $\pi_i=0$ for all $i$. The rebalancing step (Definition 7) then picks a nonnegative MES budget profile $(b_i)_{i\in N}$ with $\sum_i b_i=\alpha B$ maximizing $\min_{i\in N}(\pi_i+b_i)=\min_i b_i$.
--
--   If $b$ is such a rebalanced profile and $\alpha_{\text{Null}}$ is the resulting minimum voter budget share (Definition 9),
--
--   $$
--   \alpha_{\text{Null}}=\frac{n\cdot\min_{i\in N}(\pi_i+b_i)}{B},
--   $$
--
--   then
--
--   $$
--   \alpha_{\text{Null}}=\alpha .
--   $$
--
--   This is the first claim of Proposition 3, which orders the minimum voter budget shares of the pre-allocation methods as $\alpha=\alpha_{\text{Null}}\le\alpha_{\text{Value-Based}}\le\alpha_{\text{Equal-Split}}\le\alpha_{\text{MES-Style}}$.
--
--   **Formalization Note** Uses `IsRebalanced` and `IsMinimumVoterBudgetShare` from the platform definitions. The Null payment profile is the constant function $0$.
-- source:
--   arXiv:2606.23320v2, Appendix A, proof of Proposition 3 (first claim: alpha = alpha_Null); Definitions 7 and 9

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

/-- Proposition 3, first claim: under the Null pre-allocation method (all stage-1 payments are
zero), the minimum voter budget share produced by rebalancing equals the available share `α`. -/
theorem min_share_null_eq {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (hB : 0 < I.budget) (b : Fin n → ℝ)
    (hb : IsRebalanced I α (fun _ => 0) b) (αM : ℝ)
    (h : IsMinimumVoterBudgetShare I (fun _ => 0) b αM) : αM = α := by sorry

end MixedPB
