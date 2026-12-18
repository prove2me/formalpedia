-- Prove2me | Theorems.hex_0f.hex_d5.Thm_MixedPB_min_share_mono_of_payments_le
-- name    : MixedPB.min_share_mono_of_payments_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:05:54.483278+00:00
-- url     : https://prove2.me/theorems/0fd580f3-4531-5b4e-b21f-1e255a8f9180
-- title:
--   Minimum voter budget share is monotone in stage-1 payments
-- statement:
--   **Higher pre-allocation payments yield a higher minimum voter budget share.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$ and total budget $B>0$, and an available MES budget share $\alpha$. For a stage-1 payment profile $\pi=(\pi_i)_{i\in N}$, the rebalancing step of Definition 7 picks a nonnegative MES budget profile $(b_i)_{i\in N}$ with $\sum_i b_i=\alpha B$ that maximizes the minimum total endowment
--
--   $$
--   L(\pi,b)=\min_{i\in N}\,(\pi_i+b_i).
--   $$
--
--   The resulting *minimum voter budget share* (Definition 9) is $\alpha_M = n\,L(\pi,b)/B$.
--
--   Let $\pi,\pi'$ be two payment profiles with $\pi_i\le\pi'_i$ for every voter $i$, let $b$ be a rebalanced profile for $\pi$ and $b'$ one for $\pi'$ (same $\alpha$), and let $\alpha_M$ and $\alpha_{M'}$ be the corresponding minimum voter budget shares. Then
--
--   $$
--   \alpha_M\le\alpha_{M'} .
--   $$
--
--   This is the monotonicity fact at the heart of the proof of Proposition 3, which orders the minimum voter budget shares of the four pre-allocation methods: $\alpha=\alpha_{\text{Null}}\le\alpha_{\text{Value-Based}}\le\alpha_{\text{Equal-Split}}\le\alpha_{\text{MES-Style}}$.
--
--   **Formalization Note** Uses `IsRebalanced` (Definition 7's rebalancing step) and `IsMinimumVoterBudgetShare` (Definition 9, normalized by $B$) from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix A, proof of Proposition 3 (claim: if pi^M_i <= pi^M'_i for all i then alpha_M <= alpha_M'); Definitions 7 and 9

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

/-- Key step of Proposition 3: if every voter's stage-1 payment weakly increases, the minimum
voter budget share produced by the rebalancing step weakly increases. -/
theorem min_share_mono_of_payments_le {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π π' b b' : Fin n → ℝ)
    (hπ : ∀ i, π i ≤ π' i) (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α π' b')
    (hB : 0 < I.budget) (αM αM' : ℝ)
    (h : IsMinimumVoterBudgetShare I π b αM) (h' : IsMinimumVoterBudgetShare I π' b' αM') :
    αM ≤ αM' := by sorry

end MixedPB
