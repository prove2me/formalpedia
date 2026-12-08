-- Prove2me | Theorems.hex_1a.hex_84.Thm_TCS500_Atlas_TCS0946
-- name    : TCS500.Atlas.TCS0946
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:28.704739+00:00
-- url     : https://prove2.me/theorems/1a843e67-e8a2-54de-8991-1df2cdce532b
-- title:
--   Hypergraph cut sparsifiers with \(O(n/\varepsilon ^{2})\) hyperedges (TCS-0946)
-- statement:
--   Does there exist a universal constant $C>0$ such that every nonnegatively weighted hypergraph $H$ on $V=[n]$, $n\ge2$, and every real $0<\varepsilon<1/2$ admit a nonnegatively weighted hypergraph $H'$ on the same vertices with $|E'|\le Cn/\varepsilon^2$ and $(1-\varepsilon)\operatorname{cut}_H(S)\le\operatorname{cut}_{H'}(S)\le(1+\varepsilon)\operatorname{cut}_H(S)$ for every $S\subseteq V$?
--
--   For $n\ge2$, write $V=[n]=\{1,\ldots,n\}$. A weighted hypergraph $H=(V,E,w)$ has a set $E\subseteq\{e\subseteq V:|e|\ge2\}$ and finite nonnegative real weights $w:E\to\mathbb R_{\ge0}$. For every $S\subseteq V$, set $\operatorname{cut}_H(S)=\sum_{\substack{e\in E:\ e\cap S\ne\varnothing,\\e\cap(V\setminus S)\ne\varnothing}}w(e)$. Thus each crossing hyperedge contributes its weight exactly once, regardless of the number of vertices on either side. Empty and singleton edges are omitted because they cross no cut; repeated edges can be merged by summing weights. The approximating hypergraph $H'=(V,E',w')$ follows the same rules. Its edge set may contain any subsets of the original vertex set, not necessarily original edges; additional vertices are forbidden. Size is $|E'|$, rather than the sum of edge cardinalities or a bit-encoding length. The same approximation must hold for all cuts simultaneously, and a zero-valued original cut must remain exactly zero. The empty edge set is allowed. This is an existence question with no construction-time, randomness or rational-weight restriction. The constant $C$ is independent of dimension, accuracy, hyperedge count, maximum edge size and weights.
--
--   Give a complete Lean-checked proof of this universal existence theorem with one constant $C$, or prove its logical negation in Lean: for every $C>0$, some permitted $n,H,\varepsilon$ has no same-vertex weighted hypergraph meeting both the size and all-cut guarantees. A refutation must allow arbitrary nonnegative replacement hyperedges, not just sampled original edges. A size bound retaining an unbounded logarithmic factor does not establish the stated theorem.
-- source:
--   TCS-0946, Hypergraph cut sparsifiers with \(O(n/\varepsilon ^{2})\) hyperedges, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0946. Robert Krauthgamer Problem 91: Cut-Sparsification of Hypergraphs, Warwick 2018 problem contributed by Robert Krauthgamer; allows a weighted hypergraph on the same vertices, without requiring a subhypergraph https://sublinear.info/index.php?title=Open_Problems:91. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean (AtlasA.TCS0946).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS0946 :
    AtlasA.TCS0946 := by sorry
