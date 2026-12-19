-- Prove2me | Theorems.hex_01.hex_96.Thm_ChoresWMMS_ELB_total_recipient_cost
-- name    : ChoresWMMS.ELB.total_recipient_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:06:58.004615+00:00
-- url     : https://prove2.me/theorems/0196d5ce-529f-54ca-a4fa-c45989726a78
-- title:
--   Below factor $q$, total recipient cost equals the total price $K$
-- statement:
--   Below factor $q$, the total recipient cost of an allocation equals the total price $K$.
--
--   Consider the lower-bound instance $I_{t,K}$ ($t\ge4$, $K\ge t+1$) with $q=(1+1/t)^{t-3}$. Give each chore of block $M_j$ the price $p_h=1/n_j$, so the total price is $\sum_j n_j\cdot(1/n_j)=K$. Let $A$ be an $\alpha$-WMMS allocation with $\alpha<q$, and write $c_i(A_i)$ for the cost to agent $i$ of her bundle $A_i$. Then
--   $$
--   \sum_{i} c_i(A_i)\;=\;K .
--   $$
--
--   This is the counting step of the lower-bound proof of Theorem 5.2. Every chore given to a nonroot agent comes from a later block (forbidden-edge step) and so costs its recipient exactly its price, and the root values every chore at its price. Combined with the bound $c_i(A_i)\le\alpha\mu_i$ and Theorem 5.5, it yields $K\le\alpha q(t+K-1)$.
--
--   **Formalization Note** Groups and blocks are 0-indexed (the root is group $0$), $n_a=2^a$, and the sum runs over all agents (nodes) of the instance.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.3, p. 14, Lower bound: 'Give each item of block M_j price p_h = 1/n_j. Total price is K. ... Hence every item received by a nonroot agent comes from a later block and has recipient cost equal to its price. The root also values every item at its price. Therefore the allocation’s total recipient cost is exactly K.'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem total_recipient_cost (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) (α : ℝ) (hα : α < q t)
    (A : Node K → Node K) (hA : IsApproxWMMS (inst t K) α A) :
    ∑ x : Node K, (inst t K).cost x (bundle A x) = K := by sorry

end ChoresWMMS.ELB
