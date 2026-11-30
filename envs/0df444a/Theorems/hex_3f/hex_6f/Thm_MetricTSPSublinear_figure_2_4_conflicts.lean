-- Prove2me | Theorems.hex_3f.hex_6f.Thm_MetricTSPSublinear_figure_2_4_conflicts
-- name    : MetricTSPSublinear.figure_2_4_conflicts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:22:04.449999+00:00
-- url     : https://prove2.me/theorems/3f6fce1d-2c27-5ee8-96ae-31d07ca5a8ec
-- title:
--   Figure 2.4: conflicts $(2,6),(3,5),(3,6)$ and the cover $\{a_3,b_6\}$
-- statement:
--   The worked example of **Figure 2.4** in the technical overview of Azarmehr–Behnezhad: "let the initial weights be 3 for all tree edges. In the conflict graph (b), segments above $u$ and $v$ have a conflict for $(i,j)=(2,6),(3,6),(3,5)$, that is, when $i+j>7$." Panel (c) shows the shortened tree after erasing the cover $\{a_3,b_6\}$, with "$2+5=7$".
--
--   **Setting.** Two subtrees share the root $r$. The vertex $u$ has height $h_u=3$ and $v$ has height $h_v=6$, both in unit segments, and $d(u,v)=7$. The $i$-th segment above $u$ is $a_i$ and the $j$-th segment above $v$ is $b_j$. They conflict when $i+j>d(u,v)$.
--
--   **Claim.**
--
--   1. The conflicting index pairs are exactly
--   $$\{(i,j)\in[1,3]\times[1,6]:\ i+j>7\}=\{(2,6),(3,5),(3,6)\}.$$
--   2. Erasing $a_3$ and $b_6$ covers every conflict: each conflicting pair has $i=3$ or $j=6$.
--   3. After erasing them, $u$ and $v$ are at distance $2$ and $5$ from the root, and $(3-1)+(6-1)=7\le d(u,v)$.
--   4. Erasing $b_6$ alone does not cover all conflicts, because the conflict $(3,5)$ remains.
--
--   This illustrates the reduction of optimal integral shortening to minimum vertex cover in the conflict graph.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2 (technical overview), Figure 2.4 (p.9)

import Mathlib

namespace MetricTSPSublinear

theorem figure_2_4_conflicts :
    (Finset.Icc 1 3 ×ˢ Finset.Icc 1 6).filter (fun p : ℕ × ℕ => 7 < p.1 + p.2) = {(2, 6), (3, 5), (3, 6)} ∧
    (∀ p ∈ (Finset.Icc 1 3 ×ˢ Finset.Icc 1 6).filter (fun p : ℕ × ℕ => 7 < p.1 + p.2), p.1 = 3 ∨ p.2 = 6) ∧
    (3 - 1) + (6 - 1) ≤ 7 ∧
    ¬ (∀ p ∈ (Finset.Icc 1 3 ×ˢ Finset.Icc 1 6).filter (fun p : ℕ × ℕ => 7 < p.1 + p.2), p.2 = 6) := by sorry

end MetricTSPSublinear
