-- Prove2me | Theorems.hex_37.hex_df.Thm_TCS500_Atlas_TCS6652
-- name    : TCS500.Atlas.TCS6652
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:28.294937+00:00
-- url     : https://prove2.me/theorems/37dfdbf4-a222-50a9-b185-b7422d7439d2
-- title:
--   Erdős–Hajnal conjecture (TCS-6652)
-- statement:
--   For each integer $h\ge 2$ and each undirected simple graph $H$ on $[h]$, is there a real constant $c_H>0$ such that, for every integer $n\ge 1$ and every undirected simple graph $G$ on $[n]$ containing no induced copy of $H$,
--
--   $$
--   \max\{\alpha(G),\omega(G)\}\ge n^{c_H}?
--   $$
--
--    The exponent is chosen after the entire forbidden graph $H$ and before the host graph $G$; the assertion must hold for all such $H$.
--
--   Write $[m]=\{0,1,\ldots,m-1\}$. A simple undirected graph on $[m]$ is a symmetric irreflexive adjacency relation on this set; it has no loops or multiple edges. An induced copy of $H$ in $G$ is an injection $f:[h]\to[n]$ such that $u$ and $v$ are adjacent in $H$ if and only if $f(u)$ and $f(v)$ are adjacent in $G$, for every distinct $u,v\in[h]$. Both edges and nonedges must be preserved. A clique is a vertex subset in which every distinct pair is adjacent, and an independent or stable set is one in which every distinct pair is nonadjacent. The integers $\omega(G)$ and $\alpha(G)$ are their respective maximum cardinalities; a homogeneous set in this card means a clique or an independent set. The right side $n^{c_H}$ is an ordinary positive-real power, and the integer on the left is compared as a real number. The constant $c_H$ may depend on all of $H$, but not on $G$ or $n$. There is no additional degree, density, dimension or algorithmic promise. All positive host sizes, including $n<h$, are included. This is an existence statement, with no required algorithm for computing $c_H$ or finding the homogeneous set. A hereditary graph class is closed under isomorphism and induced subgraphs; a proper such class omits some finite graph.
--
--   Supply a complete mathematically correct proof checked in Lean of the displayed proposition or its logical negation. A positive answer proves existence of a positive exponent for every finite forbidden graph and the homogeneous-set guarantee for every permitted host graph. A negative answer proves that there is one fixed graph $H$ with $|V(H)|\ge2$ such that, for every real $c>0$, some positive integer $n$ and some $H$-free graph $G$ on $[n]$ satisfy $\max\{\alpha(G),\omega(G)\}<n^c$. The witness host graph may depend on $c$, but the forbidden graph must be the same for all $c$. Failure of one proposed exponent or verification of finitely many host sizes does not establish this negation. No numerical approximation to an optimal exponent is being requested.
-- source:
--   TCS-6652, Erdős–Hajnal conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6652. Paul Erdős; András Hajnal Ramsey-type theorems, Discrete Applied Mathematics 25(1–2):37–52, DOI 10.1016/0166-218X(89)90045-0. Bibliography checked in the Rényi institute Erdős catalogue; direct PDF retrieval failed. Original result and historical attribution corroborated by the checked 2024 and 2026 primary papers. https://mathweb.ucsd.edu/~asuk/erdos_hajnal.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Graphs.lean (Atlas500.GroupC.TCS6652).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS6652 :
    Atlas500.GroupC.TCS6652 := by sorry
