-- Prove2me | Theorems.hex_27.hex_18.Thm_MetricTSPSublinear_claim_9_12_merge_weight
-- name    : MetricTSPSublinear.claim_9_12_merge_weight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:15:30.131024+00:00
-- url     : https://prove2.me/theorems/27187fa2-7e47-5032-8f8e-643826f10152
-- title:
--   Claim 9.12: weight of the merge tree, $w(C)=\sum_{u\ne z}h_u-\sum_R g_{uv}$
-- statement:
--   The weight formula for the merge tree of **Claim 9.12** of Azarmehr–Behnezhad, i.e. the first equality in "$w(C)=\sum_{u\neq z}h_u-\sum_{(u,v)\in R}g_{uv}$". The construction (Section 9.4, p.43) reads: "when we process an edge $(u,v)$, we connect their components at depth $g_{uv}$ … We create a new vertex $r$ in the Steiner tree, assign it a depth $h_r=g_{uv}$, and connect it to $r_1$ and $r_2$ with weights $d_C(r,r_1)=h_{r_1}-h_r$ and $d_C(r,r_2)=h_{r_2}-h_r$ … After all edges are processed, connect the root $r$ of the component containing $S\setminus\{z\}$ to $z$ with an edge of weight $h_r$."
--
--   **Setting.**
--
--   1. $T=S\setminus\{z\}$ is the set of terminals other than $z$, with depths $h_u$ for $u\in T$.
--   2. The construction performs $k$ merges $j=1,\dots,k$, one per edge of the maximum spanning tree $R$. Merge $j$ creates a node of depth $g_j$, the Gromov product of its edge, and has two children $c_1(j),c_2(j)$. Each child is either a terminal of $T$ or an earlier merge node.
--   3. The depth of a node is $h_u$ for a terminal $u$ and $g_j$ for merge node $j$.
--   4. The last merge creates the root. Every terminal of $T$, and every merge node other than the root, is a child of exactly one merge. This is stated as an equality of multisets of children.
--   5. The weight of the tree is
--   $$w(C)=\sum_{j=1}^k\Big(\big(h(c_1(j))-g_j\big)+\big(h(c_2(j))-g_j\big)\Big)+g_{\mathrm{last}},$$
--   where the final term is the edge from the root to $z$.
--
--   **Claim.**
--   $$w(C)=\sum_{u\in T}h_u-\sum_{j=1}^kg_j .$$
--
--   Since the merges correspond to the edges of $R$, the right-hand side is $\sum_{u\neq z}h_u-\sum_{(u,v)\in R}g_{uv}$. The published `claim_9_12_loads` bounds this from below by $\sum_Ay_A$.
--
--   **Formalization Note** Nodes are `V ⊕ Fin k` (terminals or merge indices), the depth is `Sum.elim hT g`, and the exactly-once condition is an equality of multisets of children.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.4, the merge-tree construction (p.43) and the weight computation in the proof of Claim 9.12 (p.44)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_12_merge_weight {V : Type} [DecidableEq V] (T : Finset V) (k : ℕ) (last : Fin k)
    (c₁ c₂ : Fin k → V ⊕ Fin k) (hT : V → ℝ) (g : Fin k → ℝ)
    (hch : (Finset.univ : Finset (Fin k)).val.bind (fun j => ({c₁ j, c₂ j} : Multiset (V ⊕ Fin k)))
      = T.val.map Sum.inl + (Finset.univ.erase last).val.map Sum.inr) :
    let h : V ⊕ Fin k → ℝ := Sum.elim hT g
    ∑ j, ((h (c₁ j) - g j) + (h (c₂ j) - g j)) + g last = ∑ u ∈ T, hT u - ∑ j, g j := by sorry

end MetricTSPSublinear
