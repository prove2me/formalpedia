-- Prove2me | Theorems.hex_07.hex_92.Thm_MixedPB_theorem_3_fails_for_groups_of_three
-- name    : MixedPB.theorem_3_fails_for_groups_of_three
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:50:57.741996+00:00
-- url     : https://prove2.me/theorems/07928ecc-3f1b-5b46-b52c-0026a94096c2
-- title:
--   Theorem 3 already fails for a group of three voters
-- statement:
--   **The positive result for groups of at most two voters is tight: Theorem 3 already fails for a group of three voters.**
--
--   [Theorem 3 holds for groups of at most two voters](p2m:theorem/6c944418-826b-5f29-b227-c8c62e9ca56d). That statement says: after Greedy and $\mathrm{MES}^{\mathrm{Equal\text{-}Split}}$, every group $N'$ with $|N'|\le2$ and every pair $Q$ of commonly approved unselected projects has a member $i$ with
--   $$
--   c(A_i\cap P^*)+c(Q)>\alpha^{\mathrm{Equal\text{-}Split}}\frac{|N'|B}{n}.
--   $$
--   This theorem says that the same statement with $|N'|\le 3$ is false.
--
--   The counterexample has $n=9$ voters, $B=B_{MES}=13.5$, $B_G=6.095$, and six projects:
--
--   1. $p_1,p_2$ of cost $1$, approved by voters $0,1,2$;
--   2. $F$ of cost $1.5$, approved by voters $0,3,4$;
--   3. $q$ of cost $0.99$, approved by voter $0$;
--   4. $E$ of cost $2.5$, approved by voters $1,2,5$;
--   5. $G$ of cost $3.6$, approved by voters $5,6,7$.
--
--   How the execution unfolds:
--
--   - **Greedy.** Standard Greedy (ties at support $3$ broken towards larger projects) selects $G$, then $F$, and then the single-supporter project $q$, since $p_1$ and $p_2$ no longer fit.
--   - **Equal-Split.** Voter $0$ is charged $1.49$ of the water level $L=1.5$, and $\alpha^{\mathrm{Equal\text{-}Split}}=Ln/B=1$.
--   - **MES.** It buys $E$ at rate $11/25$, strictly below the rate $99/200$ of $p_1$ and $p_2$. Voters $1,2$ are then left with $0.4$ each and voter $0$ with $0.01$, so $p_1,p_2$ become unaffordable.
--
--   For $N'=\{0,1,2\}$ and $Q=\{p_1,p_2\}$, the satisfactions are $2.49,2.5,2.5$. So $c(A_i\cap P^*)+c(Q)\le 4.5=1\cdot\frac{3\cdot 13.5}{9}$ for all three voters. Both tie-breaks agree with the paper's convention of favouring large projects, and the MES run has no ties.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12); Definitions 7-9; counterexample constructed for this platform

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_fails_for_groups_of_three :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ 3)
      (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = 2),
      ∃ i ∈ N', αE * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + costSet I Q) := by sorry

end MixedPB
