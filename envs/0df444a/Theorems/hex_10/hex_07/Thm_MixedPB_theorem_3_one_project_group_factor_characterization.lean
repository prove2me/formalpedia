-- Prove2me | Theorems.hex_10.hex_07.Thm_MixedPB_theorem_3_one_project_group_factor_characterization
-- name    : MixedPB.theorem_3_one_project_group_factor_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:42:52.13499+00:00
-- url     : https://prove2.me/theorems/1007e2a7-a10e-555d-b30f-56aeac877955
-- title:
--   Theorem 3, one project, groups of size at most $: holds iff $\theta\le\frac{g+1}{2g}$
-- statement:
--   **The optimal one-project factor for groups of at most $g$ voters is exactly $\frac{g+1}{2g}$.**
--
--   Consider the rule that runs Greedy with budget $B_G\ge0$ from $\emptyset$, obtaining $P_0$. It then runs MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $g\ge1$ and $\theta\in\mathbb R$. The following are equivalent:
--
--   1. for every instance and execution, every nonempty group $N'$ with $|N'|\le g$, and every project $q\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)>\theta\,\alpha_E\,\frac{|N'|\,B}{n};
--   $$
--   2. $\theta\le\frac{g+1}{2g}$.
--
--   So the exact factor is $1$ for single voters, $\frac34$ for pairs, $\frac23$ for groups of at most three, and it decreases to $\frac12$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_group_factor_characterization (g : ℕ) (hg : 1 ≤ g) (θ : ℝ) :
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ g)
      (q : P) (hq : q ∈ commonApproved I N' \ Pstar),
      ∃ i ∈ N', αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + I.cost q) ↔ θ ≤ ((g : ℝ) + 1) / (2 * g) := by sorry

end MixedPB
