-- Prove2me | Theorems.hex_2a.hex_68.Thm_MixedPB_ejr_plus_implies_ejr1
-- name    : MixedPB.ejr_plus_implies_ejr1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:27:04.310216+00:00
-- url     : https://prove2.me/theorems/2a68f968-448e-58ca-825e-be43a3879aaf
-- title:
--   EJR+ up to any project implies EJR1
-- statement:
--   $\alpha$-budget EJR+ up to any project implies $\alpha$-budget EJR up to one project (EJR1).
--
--   Let $I$ be a participatory-budgeting instance with budget $B$ and $n$ voters, let $\alpha\in\mathbb R$, and let $P^*$ be an outcome. Suppose $P^*$ satisfies $\alpha$-budget EJR+ up to any project (Definition 3): for every nonempty group $N'$ and every project $p\notin P^*$ approved by all of $N'$, some $i\in N'$ has
--   $$
--   \alpha\,\frac{|N'|}{n}B<c(A_i\cap P^*)+c(p).
--   $$
--   Then $P^*$ satisfies $\alpha$-budget EJR1 (Definition 14). That is, for every $\alpha$-budget $T$-cohesive group $N'$ (all voters of $N'$ approve $T$, and $c(T)\le\alpha\frac{|N'|}{n}B$), either $T\subseteq P^*$, or some $i\in N'$ and some $p\in A_i\setminus P^*$ satisfy
--   $$
--   c(T)<c(A_i\cap P^*)+c(p).
--   $$
--
--   The paper cites this implication from Brill and Peters (Section 7.1 / Appendix, before Definition 15). Together with EJR+ of MES it gives EJR1 of MES.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix (EJR variants): 'EJR+ up to any project implies EJR1 [BrPe23a]', after Definition 14; Definitions 3, 12, 14; arXiv 2606.23320v2

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem ejr_plus_implies_ejr1 {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P) (h : EJRPlus I α Pstar) :
    EJR1 I α Pstar := by sorry

end MixedPB
