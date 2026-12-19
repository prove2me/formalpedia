-- Prove2me | Theorems.hex_37.hex_6f.Thm_ChoresWMMS_thm4_instance_counts
-- name    : ChoresWMMS.thm4_instance_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:01:42.491551+00:00
-- url     : https://prove2.me/theorems/376f92e6-5790-560f-9e74-dc502691c386
-- title:
--   Theorem 4 instance: $|G_i|=\Delta^{i-1}$, $|M_i|=m_i$, $|M_i^2|=n_i$, $W_i=2^{i-2}$
-- statement:
--   This verifies the group and block sizes of the lower-bound instance $I$ of Theorem 4 (Section 5.1).
--
--   For an integer $k\ge1$ let $\Delta=2^k$. The instance has agent groups $G_1,\dots,G_k$ and item blocks $M_1,\dots,M_k$, where $M_i=M_i^1\cup M_i^2$ for $i\ge2$, with
--   $$n_i=\Delta^{i-1},\qquad m_1=1,\qquad m_i=\tfrac32\Delta^{i-1}\ (i\ge2),\qquad w_1=1,\qquad w_i=\frac{2^{i-2}}{n_i}\ (i\ge2).$$
--   Then:
--
--   1. $|G_i|=\Delta^{i-1}=n_i$ for $1\le i\le k$;
--   2. $|M_1|=m_1=1$;
--   3. $|M_i|=m_i$ and $|M_i^2|=\Delta^{i-1}=n_i=\frac23m_i$ for $2\le i\le k$;
--   4. the total weight of $G_i$ is $W_i=n_iw_i=2^{i-2}$ for $2\le i\le k$.
--
--   These are the stated parameters "Denote by $n_i$ and $m_i$ the numbers of agents and items in $G_i$ and $M_i$", "$|M_i^1|=\frac13m_i=\frac12n_i$ and $|M_i^2|=\frac23m_i=n_i$" and "the total weight of agents in $G_i$ is $W_i=n_i\cdot w_i=2^{i-2}$". The theorem checks that the concrete Lean instance realizes them.
--
--   **Formalization Note** Agents are `T4Agent k`, with group `agentGroup`; items are `T4Item k`, with block `itemGroup` and $M_i^2$-indicator `isM2 i`; $m_i$ is `T4.blockSize k i` and $w_i$ is `T4.weight k i`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.1, p. 16: 'Denote by n_i and m_i the numbers of agents and items in G_i and M_i ... For 1 <= i <= k, let n_i = Delta^{i-1}, and m_1 = 1 and m_i = 3/2 n_i ... the total weight of agents in G_i is W_i = n_i w_i = 2^{i-2} ... |M^1_i| = m_i/3 = n_i/2 and |M^2_i| = 2m_i/3 = n_i'

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem thm4_instance_counts (k : ℕ) (hk : 1 ≤ k) :
    (∀ i, 1 ≤ i → i ≤ k →
      (univ.filter (fun a : T4Agent k => T4.agentGroup a = i)).card = (2 ^ k) ^ (i - 1)) ∧
    (univ.filter (fun x : T4Item k => T4.itemGroup x = 1)).card = T4.blockSize k 1 ∧
    (∀ i, 2 ≤ i → i ≤ k →
      (univ.filter (fun x : T4Item k => T4.itemGroup x = i)).card = T4.blockSize k i ∧
      (univ.filter (fun x : T4Item k => T4.isM2 i x = true)).card = (2 ^ k) ^ (i - 1)) ∧
    (∀ i, 2 ≤ i → i ≤ k →
      (((2 ^ k) ^ (i - 1) : ℕ) : ℝ) * T4.weight k i = 2 ^ (i - 2)) := by sorry

end ChoresWMMS
