-- Prove2me | Theorems.hex_47.hex_27.Thm_MixedPB_equal_split_arbitrary_preselection_no_min_share_guarantee
-- name    : MixedPB.equal_split_arbitrary_preselection_no_min_share_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:57:34.855576+00:00
-- url     : https://prove2.me/theorems/4727230f-7638-5ae1-a9e8-ae3ccb65d543
-- title:
--   Equal-Split from an arbitrary pre-selection: no guarantee at the minimum-share scale
-- statement:
--   **With an arbitrary pre-selected set, MES with Equal-Split has no guarantee relative to the minimum voter budget share.**
--
--   Fix $\theta>0$ and a positive integer $k$. Consider MES with cost satisfaction run from an arbitrary pre-selected set $P_0$ (not necessarily produced by Greedy), with:
--
--   1. Equal-Split payments $\pi$ for $P_0$;
--   2. a pre-allocation profile $b$ with some available share $\alpha$ (Definition 7);
--   3. the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then there is an instance on which the outcome $P^*$ violates $\theta\alpha_E$-budget EJR up to $k$ projects (Definition 15).
--
--   This is the $\alpha_E$-scale reading of Proposition 6. On its instance every voter has total endowment $\pi_i+b_i=1=B/n$, so $\alpha_E=1$, while the outcome violates $\tfrac{1}{2l}$-budget EJR up to $k$ projects for every $l$. Theorem 3, by contrast, guarantees $\tfrac12\alpha_E$-budget EJR+ up to one project when $P_0$ is produced by Greedy, so the Greedy origin of $P_0$ is essential there.
--
--   **Formalization Note** The statement is the negation of the universally quantified guarantee, over finite project types in `Type`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 6 (Appendix, pp. 27-28) read at the alpha_E scale (Definition 9); contrast with Theorem 3.

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem equal_split_arbitrary_preselection_no_min_share_guarantee (θ : ℝ) (hθ : 0 < θ)
    (k : ℕ) (hk : 0 < k) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJRk I (αE * θ) k Pstar := by sorry

end MixedPB
