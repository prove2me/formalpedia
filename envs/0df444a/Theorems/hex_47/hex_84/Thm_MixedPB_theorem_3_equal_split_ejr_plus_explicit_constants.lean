-- Prove2me | Theorems.hex_47.hex_84.Thm_MixedPB_theorem_3_equal_split_ejr_plus_explicit_constants
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_explicit_constants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:07:21.600385+00:00
-- url     : https://prove2.me/theorems/47842c73-cd99-556d-b6c5-ac7d5c04008e
-- title:
--   Theorem 3 with explicit factors $3/10$ ($k=1$) and $(k-1)(1-e^{-1/(k-1)})$ ($k\ge2$)
-- statement:
--   **Theorem 3 with explicit constant factors.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome. Then:
--
--   1. $P^*$ satisfies $\tfrac{3}{10}\,\alpha_E$-budget EJR+ up to one project;
--   2. for every integer $k\ge2$, $P^*$ satisfies $\gamma_k\,\alpha_E$-budget EJR+ up to $k$ projects, where
--   $$
--   \gamma_k=(k-1)\bigl(1-e^{-1/(k-1)}\bigr).
--   $$
--
--   Here "$\gamma\alpha_E$-budget EJR+ up to $k$ projects" means: for every nonempty group $N'$ and every set $Q$ of exactly $k$ projects approved by all voters of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\gamma\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   For $k=2$ the factor is $\gamma_2=1-1/e\approx0.632$, and $\gamma_k$ increases to $1$ as $k\to\infty$. Theorem 3 of the source asserts the factor $1$ for $k=2$; that claim is false (the guarantee fails already at the factor $703/800$), and this theorem gives a valid constant-factor replacement. It improves the earlier proved bounds $3-2\sqrt2\approx0.172$ ($k=1$) and $6-4\sqrt2\approx0.343$ ($k=2$).
--
--   **Formalization Note** The statement uses the platform definitions `IsGreedyOutcome`, `IsEqualSplitPayment`, `IsPreallocationProfile`, `IsMinimumVoterBudgetShare`, `IsCostMESOutcome` and `EJRPlusK`. The parameter $\alpha$ of the pre-allocation profile is arbitrary.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_explicit_constants {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (3 / 10)) 1 Pstar ∧
    ∀ k : ℕ, 2 ≤ k →
      EJRPlusK I (αE * (((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))))) k Pstar := by sorry

end MixedPB
