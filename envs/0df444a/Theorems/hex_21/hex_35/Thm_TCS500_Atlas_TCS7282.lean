-- Prove2me | Theorems.hex_21.hex_35.Thm_TCS500_Atlas_TCS7282
-- name    : TCS500.Atlas.TCS7282
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:00.885597+00:00
-- url     : https://prove2.me/theorems/2135adfb-d207-59e8-9f0f-8a5a1b2f4b8c
-- title:
--   Vertex Cover approximation below factor two (TCS-7282)
-- statement:
--   Do there exist a rational constant $\varepsilon\in(0,1)$, a uniform deterministic algorithm $A$, and integers $B,k\ge1$ such that, on every explicitly encoded finite simple undirected graph $G$ of input bit length $N$, the algorithm halts within $B(N+1)^k$ Turing-machine steps and returns a vertex cover $S$ satisfying
--
--
--   $$
--   |S|\le(2-\varepsilon)\tau(G),\qquad
--   \tau(G)=\min\{|T|:T\subseteq V(G),\ T\text{ is a vertex cover of }G\}?
--   $$
--
--
--   The same positive improvement $\varepsilon$ and the same algorithm must work for graphs of all sizes, with no structural promise. Vertices have unit cost. The question asks for an unconditional algorithm-existence theorem or its unconditional negation.
--
--   Graphs and objective. Let $n\in\mathbb N$, $V=[n]=\{1,\ldots,n\}$, and $E\subseteq\{\{u,v\}:u,v\in V,\ u\ne v\}$. For $n=0$, the vertex set and edge set are empty. Edges are unordered pairs, with no loops or multiplicities. A set $S\subseteq V$ is a vertex cover if every $\{u,v\}\in E$ has $u\in S$ or $v\in S$. The quantity $\tau(G)$ is the minimum cardinality of such a set; the minimum exists because the finite set $V$ itself covers every edge. All vertices have weight one, so the cost is the number selected. If $E=\varnothing$, then $\tau(G)=0$, and the approximation inequality requires the output $S=\varnothing$. Isolated vertices are allowed. The class includes disconnected, bipartite, nonbipartite, sparse and dense graphs without imposing any of those promises.
--
--   Input and output. The input is the full $n$-by-$n$ binary adjacency matrix, preceded by a self-delimiting binary encoding of $n$. One fixed encoding is $1^b0$ followed by the $b$-bit binary expansion of $n+1$, where $b=\lfloor\log_2(n+1)\rfloor+1$, followed by the matrix entries in row order. A valid input has a symmetric matrix with zero diagonal, and entry $(u,v)$ equals one exactly when $\{u,v\}\in E$. Its bit length is $N=n^2+2b+1$. This explicitly includes all vertices, including isolated ones; there is no succinct matrix generator or graph oracle. The output is an $n$-bit indicator vector, with entry one exactly at selected vertices. Reading the input and writing this output count toward time. No guarantee is required on malformed encodings. Every labeling of the vertices by $[n]$ is a valid input order on which the guarantees must hold.
--
--   Computation. The algorithm is one deterministic Turing-machine program with a fixed finite alphabet and a fixed finite number of tapes. Each step reads and writes one symbol on each tape, changes finite control and moves each head by at most one position. Work tapes are initially blank. No randomness, oracle, nonuniform advice or uncharged preprocessing is allowed. Integer or rational arithmetic, if used internally, is performed on finite binary representations with all bit operations charged. The time bound is worst-case over every valid input, rather than expected or amortized time. The constant $\varepsilon$ is chosen once with the algorithm, not supplied as a graph-dependent accuracy parameter.
--
--   Quantifiers and accuracy. The order is
--
--
--   $$
--   \exists\varepsilon\in\mathbb Q\cap(0,1)\ \exists A\ \exists B,k\in\mathbb N_{>0}\ \forall G.
--   $$
--
--
--   The time constants may depend on this chosen algorithm and improvement but not on the input graph. Requiring a rational improvement does not change the original real-constant question: any positive real improvement implies a smaller positive rational one. The objective inequality is multiplicative, with no additive error, asymptotic slack or exceptional small graphs. A guarantee strictly below two separately on each finite graph, such as $2-1/n$, does not give one improvement valid for all sizes. The numerical benchmark tolerance of 0.01 is not an additive tolerance on this approximation-ratio existence question.
--
--   Supply a complete, mathematically correct Lean-checked proof of the formal statement or its logical negation. A positive answer must specify a fixed $\varepsilon>0$, one deterministic program and common polynomial time constants, and prove termination, valid-cover output and $|S|\le(2-\varepsilon)\tau(G)$ on every valid adjacency-matrix input, including empty and edgeless graphs. A negative answer must prove that for every rational $\varepsilon\in(0,1)$ and every deterministic program having a polynomial running-time bound on all valid inputs, some graph produces an invalid cover encoding, an uncovered edge, or a cover larger than $(2-\varepsilon)\tau(G)$. It must rule out all such algorithms, not merely one rounding scheme or restricted family. A conditional result under UGC, $\mathrm{P}\ne\mathrm{NP}$, ETH or another unproved hypothesis does not establish this unconditional negation. A vanishing improvement, experiments, an estimate of the optimum without a cover, or an algorithm restricted to a graph class does not meet the stated universal guarantee.
-- source:
--   TCS-7282, Vertex Cover approximation below factor two, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7282. Vijay V. Vazirani; seminar summary by Claire Kenyon The Primal-Dual Schema for Approximation Algorithms: Where Does It Stand, and Where Can It Go?, Algorithms Seminar, 11 December 2000; §1 and §§1.1–1.2, weighted Vertex Cover and factor-two benchmark https://algo.inria.fr/seminars/sem00-01/vazirani.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean (Atlas500.GroupC.TCS7282).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7282 :
    Atlas500.GroupC.TCS7282 := by sorry
