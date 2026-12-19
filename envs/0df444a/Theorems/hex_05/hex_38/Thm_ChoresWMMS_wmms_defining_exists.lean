-- Prove2me | Theorems.hex_05.hex_38.Thm_ChoresWMMS_wmms_defining_exists
-- name    : ChoresWMMS.wmms_defining_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:31:24.357256+00:00
-- url     : https://prove2.me/theorems/0538ce0f-1c5f-5fd3-a1a2-c33a536e8ea9
-- title:
--   WMMS-defining partitions exist and are exactly the minimizers of $\max_j v_i(A_j)/w_j$
-- statement:
--   This records the basic facts behind the notion of a WMMS-defining partition (Section 2.1).
--
--   Let $(N,M,w,v)$ be an instance with positive weights and nonnegative additive costs, and let $a_i$ be an agent. For an allocation $A=(A_1,\dots,A_n)$, the unfairness ratio from $a_i$'s point of view is $\max_j v_i(A_j)/w_j$, and
--   $$\mathrm{WMMS}_i = w_i\cdot\min_{A\in\mathcal A}\ \max_{j\in[n]}\frac{v_i(A_j)}{w_j}.$$
--   A partition $A$ is WMMS-defining for $a_i$ if $v_i(A_j)/w_j\le \mathrm{WMMS}_i/w_i$ for all $j$. Then:
--
--   1. for every allocation $A$, $\mathrm{WMMS}_i\le w_i\cdot\max_j v_i(A_j)/w_j$;
--   2. $A$ is WMMS-defining for $a_i$ if and only if its unfairness ratio equals $\mathrm{WMMS}_i/w_i$, that is, $A$ attains the minimum;
--   3. a WMMS-defining partition for $a_i$ exists.
--
--   Item 3 is used throughout the paper whenever "a WMMS-defining partition" of an agent is fixed, for example in Claims 1 and 6, Lemma 2 and Lemma 4.
--
--   **Formalization Note** Allocations are functions $A : M\to N$ (complete $n$-partitions, empty bundles allowed), and the minimum is a `Finset.inf'` over the finite nonempty set of all such functions.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1, p. 5: 'WMMS_i = w_i * min_{A in calA} max_{j in [n]} v_i(A_j)/w_j ... A partition A = (A_1,...,A_n) is called a WMMS-defining partition for agent a_i, if for all j in [n], v_i(A_j)/w_j <= WMMS_i/w_i'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_defining_exists {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) :
    (∀ A : M → N, WMMS I i ≤ I.w i * unfairness I i A) ∧
    (∀ A : M → N, IsWMMSDefining I i A ↔ unfairness I i A = WMMS I i / I.w i) ∧
    (∃ A : M → N, IsWMMSDefining I i A) := by sorry

end ChoresWMMS
