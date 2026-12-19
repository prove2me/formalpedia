-- Prove2me | Theorems.hex_27.hex_d0.Thm_MixedPB_strong_ejr_plus_cardinality_satisfaction_form
-- name    : MixedPB.strong_ejr_plus_cardinality_satisfaction_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:49:47.801047+00:00
-- url     : https://prove2.me/theorems/27d0b415-1f8c-53e1-a253-b6d43b5bab75
-- title:
--   Strong EJR+ under cardinality satisfaction
-- statement:
--   Under cardinality satisfaction, Strong EJR+ up to any project takes the following explicit form.
--
--   Let $I$ be a participatory-budgeting instance with budget $B$ and $n$ voters. Use cardinality satisfaction: every approved project gives satisfaction $\mu(q)=1$. Then an outcome $P^*$ satisfies $\alpha$-budget Strong EJR+ up to any project (Definition 11) if and only if, for every project $p\notin P^*$ and every group $N'$ with $N'\cap N_p\neq\emptyset$, some voter $i\in N'$ satisfies
--   $$
--   \sum_{q\in(P^*\cup\{p\})\cap A_i}\min\Big\{\frac{c(q)}{|N'\cap N_q|},\frac{c(p)}{|N'\cap N_p|}\Big\}>\alpha\frac{B}{n}.
--   $$
--
--   Section 7.2 points out that this model captures cardinality satisfaction as well as cost satisfaction. The analogous form for cost satisfaction is stated in the paper. Here each project's contribution is capped by the smaller of the two per-member costs, while the satisfaction weights disappear.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 7.2 (general satisfaction functions, cardinality satisfaction as a special case) and Definition 11; arXiv 2606.23320v2

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem strong_ejr_plus_cardinality_satisfaction_form {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (hG : ∀ q, G.μ q = 1)
    (α : ℝ) (Pstar : Finset P) :
    StrongEJRPlus I G α Pstar ↔
      ∀ p ∉ Pstar, ∀ N' : Finset (Fin n), (N' ∩ supporters I p).Nonempty →
        ∃ i ∈ N', α * I.budget / (n : ℝ) <
          ∑ q ∈ (insert p Pstar) ∩ I.approvals i,
            min (I.cost q / ((N' ∩ supporters I q).card : ℝ))
              (I.cost p / ((N' ∩ supporters I p).card : ℝ)) := by sorry

end MixedPB
