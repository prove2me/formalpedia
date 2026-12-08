-- Prove2me | Theorems.hex_2d.hex_bd.Thm_TCS500_Atlas_TCS2783
-- name    : TCS500.Atlas.TCS2783
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:06.66564+00:00
-- url     : https://prove2.me/theorems/2dbdc661-40d5-5a45-b54b-65daa81564b8
-- title:
--   Erdős girth conjecture (TCS-2783)
-- statement:
--   For every integer $k\ge 1$, do there exist constants $c_{k}>0$ and $N_{k}$ such that, for every integer $n\ge N_{k}$, some simple undirected graph G on exactly n vertices has at least $c_{k} n^{1+1/k}$ edges and contains no cycle of length less than $2k+2$? Equivalently, is $M_{2k+2}(n)=\Omega _{k}(n^{1+1/k})$ for every fixed k, where $M_{s}(n)$ is the maximum number of edges in an n-vertex graph with no cycle shorter than s?
--
--   A simple undirected graph consists of a finite vertex set and a set of unordered pairs of distinct vertices; loops and repeated edges are not allowed. A cycle of length $\ell\ge 3$ has $\ell$ distinct vertices and the edges joining them cyclically. The girth is the length of the shortest cycle, and is +∞ for a forest. Thus “girth at least $2k+2$” forbids every cycle of lengths $3,\ldots ,2k+1$, including non-induced cycles. $M_{s}(n)$ is a maximum over all such graphs on the vertex set $\{1,\ldots ,n\}$; connectedness, regularity and efficient construction are not required. The quantifier order is $\forall k \exists c_{k},N_{k} \forall n\ge N_{k} \exists G$. Constants may depend on k, but not on n; k remains fixed as n tends to infinity. The target is the stated constant-factor asymptotic density, not merely $n^{1+1/k- o(1)}$, nor a claim for an arbitrarily sparse subsequence of n. This at-least-girth convention reproduces the source’s definition.
--
--   Prove the displayed existence claim for every fixed integer k, or refute it for at least one fixed k. Refutation means that no positive $c_{k}$ and threshold $N_{k}$ work at that k; a construction for only selected k or a smaller exponent does not settle the universal conjecture.
-- source:
--   TCS-2783, Erdős girth conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-2783. Zinovyev, Anatoliy Space-Stretch Tradeoff in Routing Revisited, DISC 2022, article 37: Section 3.2, Definitions 6–7, pp. 9–10, and Theorem 8. The source uses “girth s” to mean no cycle shorter than s, not equality of the shortest cycle length. https://doi.org/10.4230/LIPIcs.DISC.2022.37. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Graphs.lean (Atlas500.GroupC.TCS2783).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS2783 :
    Atlas500.GroupC.TCS2783 := by sorry
