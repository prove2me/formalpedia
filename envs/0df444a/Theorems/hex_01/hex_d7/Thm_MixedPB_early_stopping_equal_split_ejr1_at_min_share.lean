-- Prove2me | Theorems.hex_01.hex_d7.Thm_MixedPB_early_stopping_equal_split_ejr1_at_min_share
-- name    : MixedPB.early_stopping_equal_split_ejr1_at_min_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:08:32.562486+00:00
-- url     : https://prove2.me/theorems/01d75c60-1bf8-5732-9c68-e372ea84fca2
-- title:
--   Early-stopping Greedy + MES with Equal-Split: EJR1 at the minimum budget share
-- statement:
--   **Greedy with early stopping followed by MES with Equal-Split satisfies $\alpha_E$-budget EJR up to one project.**
--
--   Run Greedy with early stopping and budget $B_G$ from $\emptyset$, producing $P_0$. Then run MES with cost satisfaction and budget $B_{\text{MES}}$ from $P_0$, using:
--
--   1. Equal-Split payments $\pi$ for $P_0$;
--   2. the pre-allocation profile $b$ with available share $\alpha=(B_{\text{MES}}-c(P_0))/B$ (Definition 7);
--   3. the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P$ be the final outcome of the mixed execution, with any later stages. Then $P$ satisfies $\alpha_E$-budget EJR up to one project (Definition 14). That is, for every nonempty group $N'$ and every set $T$ of projects approved by all of $N'$ with
--   $$
--   c(T)\le\alpha_E\,\frac{|N'|\,B}{n},
--   $$
--   either $T\subseteq P$, or some $i\in N'$ and $p\in A_i\setminus P$ satisfy $c(T)<c(A_i\cap P)+c(p)$.
--
--   This strengthens the available-share version, since $\alpha\le\alpha_E$ (Observation 2). It contrasts with standard Greedy, where Proposition 8 shows that $\alpha_E$-EJR up to one project can fail, and the best factor lies between $\tfrac12$ and $445/514$.
--
--
--   **Update.** The upper side is now $\tfrac23$: [for every $\theta>\tfrac23$, $\theta\alpha_E$-EJR up to one project fails](p2m:theorem/2b3245b9-91e5-5bcb-97ae-f16d93e079c0). So the best factor lies in $[\tfrac12,\tfrac23]$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (early stopping case) with Definition 14 (EJR up to one project) and Observation 2; contrast with Proposition 8.

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem early_stopping_equal_split_ejr1_at_min_share
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
      (B_G :: B_MES :: laterBudgets) ∅ final)
    (hgreedyRule : GreedyR I B_G ∅ = pre)
    (hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJR1 I αE final := by sorry

end MixedPB
