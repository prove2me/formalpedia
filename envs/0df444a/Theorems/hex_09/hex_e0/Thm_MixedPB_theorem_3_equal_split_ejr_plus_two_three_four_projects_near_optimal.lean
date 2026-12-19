-- Prove2me | Theorems.hex_09.hex_e0.Thm_MixedPB_theorem_3_equal_split_ejr_plus_two_three_four_projects_near_optimal
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_two_three_four_projects_near_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:50:23.551573+00:00
-- url     : https://prove2.me/theorems/09e0960a-8280-5a99-b49c-db306fb1f92e
-- title:
--   Theorem 3 up to $k=2,3,4$ projects: factors $0.7255$, $0.8225$, $0.869$
-- statement:
--   **The rule of Theorem 3 satisfies EJR+ up to $k$ projects with the factors $0.7255$ ($k=2$), $0.8225$ ($k=3$) and $0.869$ ($k=4$).**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then the outcome $P^*$ satisfies all three of the following (Definition 8):
--
--   1. $\frac{1451}{2000}\alpha_E$-budget EJR+ up to two projects;
--   2. $\frac{329}{400}\alpha_E$-budget EJR+ up to three projects;
--   3. $\frac{869}{1000}\alpha_E$-budget EJR+ up to four projects.
--
--   For example, item 3 says: for every nonempty group $N'$ and every four projects $q_1,\dots,q_4\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q_1)+c(q_2)+c(q_3)+c(q_4)\;>\;\frac{869}{1000}\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   These improve the earlier factors $\frac{18}{25}=0.72$ ($k=2$), $\frac45$ ($k=3$) and $3\bigl(1-e^{-1/3}\bigr)\approx0.8504$ ($k=4$). Each is within $0.001$ of the supremum allowed by the rate-chain condition, which is about $0.72613$, $0.82307$ and $0.86936$.
--
--   **Formalization Note** Stated with the platform definition `EJRPlusK` at factors `αE * (1451 / 2000)`, `αE * (329 / 400)`, `αE * (869 / 1000)` and `k = 2, 3, 4`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_two_three_four_projects_near_optimal {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (1451 / 2000)) 2 Pstar ∧
    EJRPlusK I (αE * (329 / 400)) 3 Pstar ∧
    EJRPlusK I (αE * (869 / 1000)) 4 Pstar := by sorry

end MixedPB
