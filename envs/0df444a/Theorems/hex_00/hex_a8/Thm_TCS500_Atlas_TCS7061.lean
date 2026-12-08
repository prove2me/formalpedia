-- Prove2me | Theorems.hex_00.hex_a8.Thm_TCS500_Atlas_TCS7061
-- name    : TCS500.Atlas.TCS7061
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.180632+00:00
-- url     : https://prove2.me/theorems/00a81870-4049-5b53-ad7e-02a9e913facb
-- title:
--   A dichotomy for edge deletion with finitely many forbidden induced subgraphs (TCS-7061)
-- statement:
--   For every fixed finite family $\mathcal F$ of finite simple undirected graphs, is the following decision problem either in $\mathrm{P}$ or $\mathrm{NP}$-complete under polynomial-time many-one reductions? Given a finite simple graph $G=(V,E)$ and integer $k\geq0$, decide whether there is $S\subseteq E$ with $|S|\leq k$ such that $G-S$ has no induced subgraph isomorphic to any member of $\mathcal F$.
--
--   A simple undirected graph has no loops or parallel edges. For $U\subseteq V$, its induced subgraph contains every edge of $G$ with both endpoints in $U$. Graph isomorphism is an adjacency-preserving bijection of vertex sets. The class of $\mathcal F$-free graphs consists of all finite graphs with none of the forbidden induced subgraphs; it is hereditary, meaning closed under taking induced subgraphs. Deleting $S$ retains all vertices and exactly the edges in $E\setminus S$. Edges cannot be added, vertices cannot be removed, and every deleted edge costs one. The empty graph and the empty forbidden family are permitted. The input graph uses its adjacency matrix on numbered vertices; $k$ is binary. The family $\mathcal F$ is fixed before the input varies and is not part of the input to this decision problem. For each fixed family, its finite graph list may be built into the program, and polynomial exponents and constants may depend on it. A language is in $\mathrm{P}$ if a deterministic Turing machine decides it in polynomial input length. It is in $\mathrm{NP}$ if polynomial-size certificates can be checked in polynomial time. A polynomial-time many-one reduction from $K$ to $L$ is one deterministic polynomial-time function $f$ on finite binary strings such that $x\in K$ iff $f(x)\in L$. NP-completeness means membership in NP and such a reduction from every NP language. Each problem here is in NP because a deletion set can be checked and all induced copies of the finitely many fixed forbidden graphs can be enumerated in polynomial time. The dichotomy is inclusive; it assumes neither $\mathrm{P}=\mathrm{NP}$ nor its negation.
--
--   Give a complete Lean-checked proof that every finite family $\mathcal F$ satisfies the stated P-or-NP-complete alternative. Alternatively specify one finite family and prove in Lean that its decision problem is neither in P nor NP-complete under the stated reductions. A theorem for a single forbidden graph or a fixed selection of graph classes is insufficient. No separate effective procedure for classifying the family $\mathcal F$ is imposed by this proposition.
-- source:
--   TCS-7061, A dichotomy for edge deletion with finitely many forbidden induced subgraphs, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7061. Christophe Crespelle; Pål Grønås Drange; Fedor V. Fomin; Petr A. Golovach A Survey of Parameterized Algorithms and the Complexity of Edge Modification, 2020 introduction, PDF page 2: general hereditary edge-deletion dichotomy; definitions of edge modification and forbidden induced subgraphs. https://arxiv.org/abs/2001.06867. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean (AtlasA.TCS7061).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS7061 :
    AtlasA.TCS7061 := by sorry
