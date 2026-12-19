-- Prove2me | Theorems.hex_1e.hex_18.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_log_threshold_condition
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_k_log_threshold_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:19:53.921072+00:00
-- url     : https://prove2.me/theorems/1e18ea49-1528-5ffa-979d-a611c67b8ac0
-- title:
--   Theorem 3 up to $k$ projects under the log condition with a threshold alternative
-- statement:
--   **Theorem 3 up to $k$ projects, under a log condition with a threshold alternative.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P^*$ be the outcome. Let $k\ge1$ be an integer and $0<\gamma\le1$. Suppose that for every $u>0$ with $ku\le\gamma$, writing $a=\gamma-(k-1)u$,
--   $$
--   a\le\tfrac12\qquad\text{or}\qquad u\le1-a+a\ln a. \tag{C$'$}
--   $$
--   Then $P^*$ satisfies $\gamma\,\alpha_E$-budget EJR+ up to $k$ projects. That is, for every nonempty group $N'$ and every set $Q$ of exactly $k$ projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\gamma\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   Condition (C$'$) weakens the earlier log condition (C) by adding the alternative $a\le\frac12$. For $k=2$ it allows $\gamma=1-\frac{\ln2}{2}\approx0.653$, compared with $1-1/e\approx0.632$ under (C). For $k\ge3$ the best constant from (C$'$) equals the one from (C).
--
--   **Formalization Note** Condition (C$'$) is the hypothesis `hC`, with `Real.log` the natural logarithm.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_k_log_threshold_condition {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC : ∀ u : ℝ, 0 < u → (k : ℝ) * u ≤ γ →
      γ - ((k : ℝ) - 1) * u ≤ 1 / 2 ∨
      u ≤ 1 - (γ - ((k : ℝ) - 1) * u) +
        (γ - ((k : ℝ) - 1) * u) * Real.log (γ - ((k : ℝ) - 1) * u)) :
    EJRPlusK I (αE * γ) k Pstar := by sorry

end MixedPB
