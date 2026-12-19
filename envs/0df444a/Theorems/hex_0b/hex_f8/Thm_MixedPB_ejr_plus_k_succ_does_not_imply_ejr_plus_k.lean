-- Prove2me | Theorems.hex_0b.hex_f8.Thm_MixedPB_ejr_plus_k_succ_does_not_imply_ejr_plus_k
-- name    : MixedPB.ejr_plus_k_succ_does_not_imply_ejr_plus_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:35:42.777474+00:00
-- url     : https://prove2.me/theorems/0bf898b5-afd0-53aa-af0a-cc341f341b5d
-- title:
--   EJR+ up to $k+1$ projects does not imply EJR+ up to $k$ projects
-- statement:
--   For every $k\in\mathbb N$, budget EJR+ up to any $k+1$ projects does not imply budget EJR+ up to any $k$ projects (Definition 8), already for $\alpha=1$ and a single voter. So the weakening of EJR+$k$ in $k$, noted after Definition 8, is strict at every step.
--
--   Recall that an outcome $P^*$ satisfies $\alpha$-budget EJR+ up to any $k$ projects if, for every nonempty group $N'$ and every set $Q$ of exactly $k$ projects that are commonly approved by $N'$ and not selected, some member $i\in N'$ satisfies
--   $$
--   \alpha\,\frac{|N'|\,B}{n}<c(A_i\cap P^*)+c(Q).
--   $$
--
--   Consider one voter who approves $k+1$ projects, each of cost $1$, with budget $B=k+\tfrac12$, and the outcome $P^*=\emptyset$. Then
--   1. $P^*$ satisfies $1$-budget EJR+ up to any $k+1$ projects, because the only such $Q$ is the set of all projects, and $k+\tfrac12<k+1=c(Q)$;
--   2. $P^*$ violates $1$-budget EJR+ up to any $k$ projects, because any $k$ projects have $c(Q)=k\le k+\tfrac12$.
--
--   **Formalization Note** EJR+$k$ is `EJRPlusK` from `Def_MixedPB_EJRPlusK`, where $Q$ has exactly $k$ elements. The projects are `Fin (k+1)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 8 (alpha-budget EJR+ up to any k projects) and the remarks after it. Strictness complement to MixedPB.ejr_plus_k_one_iff_and_antitone.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem ejr_plus_k_succ_does_not_imply_ejr_plus_k (k : ℕ) :
    ∃ (I : Instance 1 (Fin (k + 1))) (Pstar : Finset (Fin (k + 1))),
      EJRPlusK I 1 (k + 1) Pstar ∧ ¬ EJRPlusK I 1 k Pstar := by sorry

end MixedPB
