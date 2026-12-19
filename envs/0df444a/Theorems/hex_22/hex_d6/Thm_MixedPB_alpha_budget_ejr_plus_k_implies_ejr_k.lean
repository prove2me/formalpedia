-- Prove2me | Theorems.hex_22.hex_d6.Thm_MixedPB_alpha_budget_ejr_plus_k_implies_ejr_k
-- name    : MixedPB.alpha_budget_ejr_plus_k_implies_ejr_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:10:38.088911+00:00
-- url     : https://prove2.me/theorems/22d6ed8f-4b98-5e62-829a-d659606b2108
-- title:
--   $\alpha$-budget EJR+ up to any $k$ projects implies $\alpha$-budget EJR$k$
-- statement:
--   This is the $\alpha$-budget form of Proposition 4: the arrow "$\alpha$-budget EJR+X$k$ $\Rightarrow$ $\alpha$-budget EJR$k$" in Figure 7.
--
--   Let $I=(B,P,A,c)$ be a participatory-budgeting instance with $n$ voters. Let $P^*\subseteq P$ be an outcome, $\alpha\in\mathbb R$ and $k\in\mathbb N$. Suppose $P^*$ satisfies $\alpha$-budget EJR+ up to any $k$ projects (Definition 8). That is, for every nonempty group $N'$ and every set $Q$ of exactly $k$ unselected projects approved by all members of $N'$, some $i\in N'$ has
--   $$
--   c(A_i\cap P^*)+c(Q)>\frac{\alpha|N'|B}{n}.
--   $$
--   Then $P^*$ satisfies $\alpha$-budget EJR$k$ (Definition 15). That is, for every $\alpha$-budget $T$-cohesive group $N'$:
--
--   1. either $|T\cap P^*|>|T|-k$;
--   2. or some $i\in N'$ and some $P'\subseteq A_i\setminus P^*$ with $|P'|\le k$ satisfy $c(A_i\cap P^*)+c(P')>c(T)$.
--
--   Proposition 4 states this for $\alpha=1$. Figure 7 asserts the same implication for the $\alpha$-budget versions of both axioms, which is what is needed to turn the paper's $\alpha^{\mathcal M}$-budget EJR+ guarantees into $\alpha^{\mathcal M}$-budget EJR$k$ guarantees.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix: Proposition 4 (PDF p. 26) and Figure 7 (alpha-budget arrows); Definitions 8 and 15

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem alpha_budget_ejr_plus_k_implies_ejr_k
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (k : ℕ) (Pstar : Finset P) :
    EJRPlusK I α k Pstar → EJRk I α k Pstar := by sorry

end MixedPB
