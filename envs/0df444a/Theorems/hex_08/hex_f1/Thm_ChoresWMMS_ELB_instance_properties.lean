-- Prove2me | Theorems.hex_08.hex_f1.Thm_ChoresWMMS_ELB_instance_properties
-- name    : ChoresWMMS.ELB.instance_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:14:30.964033+00:00
-- url     : https://prove2.me/theorems/08f1d3e9-66b9-57c8-94be-9661a9ee927c
-- title:
--   $I_{t,K}$ has $2^K-1$ agents and chores, positive weights, positive identically ordered costs
-- statement:
--   Basic properties of the lower-bound instance $I_{t,K}$ (Theorem 5.2).
--
--   Let $t\ge1$ and $K\ge0$ be integers. In the instance $I_{t,K}$ there are $K$ groups of agents and $K$ blocks of chores, and group and block $a$ have $n_a=2^a$ members (0-indexed). The following hold.
--
--   1. There are exactly $2^K-1$ agents, and, since chores are indexed by the same set, $2^K-1$ chores.
--   2. Every agent has strictly positive weight.
--   3. All costs are strictly positive: $v_x(h)>0$ for every agent $x$ and chore $h$.
--   4. The costs are identically ordered: if chore $h$ lies in block $b$ and chore $h'$ in block $b'\ge b$, then every agent $x$ satisfies
--   $$
--   v_x(h')\le v_x(h).
--   $$
--
--   These are the structural claims of Theorem 5.2: the lower bound $e$ already holds for instances with strictly positive, additive and identically ordered costs.
--
--   **Formalization Note** Agents and chores are both `Node K` $=\Sigma\,a<K,\ \mathrm{Fin}(2^a)$, so item 1 is a statement about `Fintype.card (Node K)`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Theorem 5.2, p. 11: 'there is an explicit instance I_{t,K} with 2^K − 1 agents and 2^K − 1 chores ... All costs are strictly positive, additive, and identically ordered'; Section 5.1 eq. (26), p. 12: 'The costs are additive, strictly positive, and nonincreasing in the same block order.'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem instance_properties (t K : ℕ) (ht : 1 ≤ t) :
    Fintype.card (Node K) = 2 ^ K - 1 ∧
    (∀ x : Node K, 0 < (inst t K).w x) ∧
    (∀ x h : Node K, 0 < (inst t K).v x h) ∧
    (∀ x h h' : Node K, (h.1 : ℕ) ≤ (h'.1 : ℕ) → (inst t K).v x h' ≤ (inst t K).v x h) := by sorry

end ChoresWMMS.ELB
