-- Prove2me | Theorems.hex_18.hex_1c.Thm_MixedPB_theorem_3_equal_split_ejr_plus_two_projects_factor_18_25
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_two_projects_factor_18_25
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:35:20.809435+00:00
-- url     : https://prove2.me/theorems/181cb176-256a-5cce-8b7f-fc1c8a9b0577
-- title:
--   Theorem 3 up to two projects holds with factor $\frac{18}{25}$
-- statement:
--   **Theorem 3 up to two projects holds with the factor $\frac{18}{25}=0.72$.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then the outcome $P^*$ satisfies $\frac{18}{25}\alpha_E$-budget EJR+ up to two projects (Definition 8 with $k=2$). That is, for every nonempty group $N'$ and every two projects $q_1,q_2\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q_1)+c(q_2)\;>\;\frac{18}{25}\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   The source's Theorem 3 claims the factor $1$, which is false: the guarantee fails at $703/800\approx0.879$. The factor $0.72$ improves the earlier $1-\frac{\ln2}{2}\approx0.653$ and $1-1/e\approx0.632$. It is close to $\approx0.726$, the best factor obtainable from the rate-chain condition.
--
--   **Formalization Note** Stated with the platform definition `EJRPlusK` at factor `αE * (18 / 25)` and `k = 2`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_two_projects_factor_18_25 {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (18 / 25)) 2 Pstar := by sorry

end MixedPB
