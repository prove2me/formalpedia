-- Prove2me | Theorems.hex_1f.hex_fa.Thm_MixedPB_theorem_3_one_project_discrete_group_criterion
-- name    : MixedPB.theorem_3_one_project_discrete_group_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:58:27.074944+00:00
-- url     : https://prove2.me/theorems/1ffac388-e1c5-57fc-a8cf-46583a9cb76e
-- title:
--   Theorem 3 up to one project: discrete criterion for groups of size $g$ ($5/9$ for $g=3$)
-- statement:
--   **Theorem 3 up to one project: a discrete criterion for groups of a fixed size.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{p\in P_0\cap A_i}c(p)/|N_p|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P^*$ be the outcome. Let $N'$ be a group of $g=|N'|\ge2$ voters, and let $q\notin P^*$ be a project approved by every member of $N'$. Let $\gamma$ be a real number such that, writing $A=\gamma g$,
--   $$
--   A-\frac{g-A}{g-1}\;\le\;\sum_{s=2}^{g}\max\Bigl(0,\;\frac{s-A}{s-1}\Bigr). \tag{D}
--   $$
--   Then some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)\;>\;\gamma\,\alpha_E\,\frac{g\,B}{n}.
--   $$
--
--   The largest $\gamma$ allowed by (D) is $2/3$ for $g=2$, $5/9$ for $g=3$, $37/76\approx0.487$ for $g=4$, about $0.387$ for $g=10$ and about $0.352$ for $g=20$. It decreases to the uniform constant $\gamma^*\approx0.3178$, the root of $2\gamma=1+\gamma\ln\gamma$. For every $g\ge3$ this beats both earlier per-group bounds, $2/(g+1)$ and $\gamma^*$. The best one-project factor for groups of size $g$ is at most $(g+1)/(2g)$, so for $g=3$ it lies in $[5/9,\,2/3]$.
--
--   **Formalization Note** The sum in (D) is written as $\sum_{j=0}^{g-2}\max\bigl(0,(j+2-\gamma g)/(j+1)\bigr)$. No sign condition on $\gamma$ is needed.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_discrete_group_criterion {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (hg2 : 2 ≤ N'.card)
    (q : P) (hq : q ∈ commonApproved I N' \ Pstar) (γ : ℝ)
    (hcrit : γ * (N'.card : ℝ) - ((N'.card : ℝ) - γ * (N'.card : ℝ)) / ((N'.card : ℝ) - 1) ≤
      ∑ j ∈ Finset.range (N'.card - 1),
        max 0 (((j : ℝ) + 2 - γ * (N'.card : ℝ)) / ((j : ℝ) + 1))) :
    ∃ i ∈ N', αE * γ * (N'.card : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + I.cost q := by sorry

end MixedPB
