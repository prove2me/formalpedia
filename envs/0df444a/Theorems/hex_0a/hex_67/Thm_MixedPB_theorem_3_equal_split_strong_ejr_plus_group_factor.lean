-- Prove2me | Theorems.hex_0a.hex_67.Thm_MixedPB_theorem_3_equal_split_strong_ejr_plus_group_factor
-- name    : MixedPB.theorem_3_equal_split_strong_ejr_plus_group_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:22:23.588424+00:00
-- url     : https://prove2.me/theorems/0a676908-33af-58f3-8f9c-df6f00d27ce3
-- title:
--   Theorem 3 with standard Greedy: Strong EJR+ factor $\frac{m}{2m-1}$ for $m$ group supporters of the missing project
-- statement:
--   **Greedy + Equal-Split + MES: a Strong EJR+ guarantee that depends on the group's support for the missing project.**
--
--   Run Greedy (either variant, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - a pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P^*$ be the outcome. Then for every project $p\notin P^*$ and every voter group $N'$ with $m=|N'\cap N_p|\ge1$, some voter $i\in N'$ satisfies
--
--   $$
--   \sum_{q\in(P^*\cup\{p\})\cap A_i}\frac{c(q)}{\max\{|N'\cap N_q|,\,m\}}\;>\;\frac{m}{2m-1}\,\alpha_E\,\frac{B}{n}.
--   $$
--
--   The left-hand side is the Strong EJR+ satisfaction for cost satisfaction (Definition 11). The factor $\frac{m}{2m-1}$ is always at least $\tfrac12$, so this refines [the uniform $\tfrac12$ bound](p2m:theorem/d4eac979-c49d-54aa-b9ab-6760c0e493f8), which is optimal over all groups. Two cases stand out:
--
--   - For $m=1$, a missing project supported by a single member of the group, the full factor $\alpha_E$ holds.
--   - For $m=2$ the factor is $\tfrac23$.
--
--   **Formalization Note** The conclusion is written with `strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q`, which equals $c(q)/\max\{|N'\cap N_q|,|N'\cap N_p|\}$. The factor is `(m : ℝ) / (2 * m - 1)` with `m = (N' ∩ supporters I p).card`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation), Definitions 7-9 and 11 (Strong EJR+ up to any project); refinement of the exact 1/2 factor by group support m.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_equal_split_strong_ejr_plus_group_factor {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    ∀ p ∉ Pstar, ∀ N' : Finset (Fin n), (N' ∩ supporters I p).Nonempty →
      ∃ i ∈ N',
        αE * (((N' ∩ supporters I p).card : ℝ) / (2 * ((N' ∩ supporters I p).card : ℝ) - 1)) *
            I.budget / (n : ℝ) <
          ∑ q ∈ (insert p Pstar) ∩ I.approvals i,
            strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q := by sorry

end MixedPB
