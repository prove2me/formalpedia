-- Prove2me | Theorems.hex_36.hex_ca.Thm_ChoresWMMS_lemma_2_g1_partition
-- name    : ChoresWMMS.lemma_2_g1_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:42:40.816918+00:00
-- url     : https://prove2.me/theorems/36caee3b-67ec-5aae-8c76-130cc3f870fb
-- title:
--   Lemma 2, $G_1$ partition: $v_1(M_i^1\text{ item}) = w_i$, $v_1(\text{two }M_i^2\text{ items}) = w_i$, $v_1(M)=\sum_b w_b = 2^{k-1}$
-- statement:
--   This records the WMMS-defining partition for the agent of $G_1$ in the proof of Lemma 2 (Section 5.1), for the lower-bound instance $I$ of Theorem 4.
--
--   Recall the instance: $\Delta = 2^k$, the group $G_i$ has $n_i=\Delta^{i-1}$ agents, $w_1 = 1$ and $w_i = 2^{i-2}/n_i$ for $i\ge 2$; the item set is $M = M_1\cup M_2\cup\dots\cup M_k$ with $|M_1| = 1$ and, for $i\ge 2$, $M_i = M_i^1\cup M_i^2$ with $|M_i^1| = n_i/2$ and $|M_i^2| = n_i$. Let $v_1$ be the cost function of the (unique) agent $a$ of $G_1$. Then, for every $k\ge 1$:
--
--   1. every item $e\in M_i^1$ ($2\le i\le k$) has cost $v_1(e) = w_i$;
--   2. any two items $e,e'\in M_i^2$ have total cost $v_1(e)+v_1(e') = w_i$;
--   3. the item of $M_1$ has cost $v_1(M_1) = w_1$;
--   4. the total cost equals the total weight:
--   $$v_1(M) \;=\; \sum_{b\in N} w_b \;=\; 2^{k-1}.$$
--
--   Items 1–3 say that in the partition "the agent of $G_1$ gets $M_1$, and every agent of $G_i$, $i\ge 2$, gets either one item of $M_i^1$ or two items of $M_i^2$", every agent receives a bundle whose $v_1$-cost is exactly her weight. Item 4 shows that this partition uses all items: there are $n_i/2 + n_i/2 = n_i$ such bundles per group, and the $v_1$-cost of $M$ is the total weight. Hence the partition is WMMS-defining and $\mathrm{WMMS}_1 = w_1$.
--
--   **Formalization Note** The instance is `thm4Instance k` from `Def_ChoresWMMS_LowerBound`, with agents `T4Agent k` (group $g+1$ for the first coordinate $g$) and items `T4Item k` (the item `Sum.inl ()` is $M_1$; `Sum.inr ⟨g, Sum.inl p⟩` and `Sum.inr ⟨g, Sum.inr q⟩` are the items of $M_{g+2}^1$ and $M_{g+2}^2$). The weights are the printed, unnormalized ones.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.1, p. 17, proof of Lemma 2: 'For the sole agent in G_1, one WMMS-defining partition is as follows: The agent in G_1 gets the sole item in M_1; each agent a_{i,j} in G_i for i >= 2 gets either exactly one item in M_i^1 or exactly two items in M_i^2. In this partition, all items are allocated ... every agent in N is allocated a set of items whose value is exactly her weight'

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem lemma_2_g1_partition (k : ℕ) (hk : 1 ≤ k) (a : T4Agent k) (ha : T4.agentGroup a = 1) :
    (∀ (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)),
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inl p⟩) = T4.weight k (g.val + 2)) ∧
    (∀ (g : Fin (k - 1)) (q q' : Fin ((2 ^ k) ^ (g.val + 1))),
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q⟩) +
          (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q'⟩) = T4.weight k (g.val + 2)) ∧
    (thm4Instance k).v a (Sum.inl ()) = (thm4Instance k).w a ∧
    ∑ e, (thm4Instance k).v a e = ∑ b, (thm4Instance k).w b ∧
    ∑ b, (thm4Instance k).w b = 2 ^ (k - 1) := by sorry

end ChoresWMMS
