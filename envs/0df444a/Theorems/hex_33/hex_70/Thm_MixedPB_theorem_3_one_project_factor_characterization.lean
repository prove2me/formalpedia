-- Prove2me | Theorems.hex_33.hex_70.Thm_MixedPB_theorem_3_one_project_factor_characterization
-- name    : MixedPB.theorem_3_one_project_factor_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:41:54.711553+00:00
-- url     : https://prove2.me/theorems/33704287-0c55-58f1-bd9a-1420ce0de190
-- title:
--   Theorem 3, one project: the guarantee holds for all instances iff $\theta\le\frac12$
-- statement:
--   **The optimal one-project factor for the rule of Theorem 3 is exactly $\frac12$.**
--
--   Consider the rule that runs Greedy with budget $B_G\ge0$ from $\emptyset$, obtaining $P_0$. It then runs MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   For a real number $\theta$, the following are equivalent:
--
--   1. for every instance and every such execution, the outcome $P^*$ satisfies $\theta\,\alpha_E$-budget EJR+ up to one project (Definition 8 with $k=1$);
--   2. $\theta\le\frac12$.
--
--   This combines the guarantee at factor $\frac12$ with the counterexamples above $\frac12$. The paper's Theorem 3 concerns two projects at factor $1$; for one project, the exact factor is $\frac12$.
--
--   **Formalization Note** The left side quantifies over all instances with project type `P : Type`, every Greedy variant and every admissible pre-allocation profile and MES run.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_factor_characterization (θ : ℝ) :
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I (αE * θ) 1 Pstar) ↔ θ ≤ 1 / 2 := by sorry

end MixedPB
