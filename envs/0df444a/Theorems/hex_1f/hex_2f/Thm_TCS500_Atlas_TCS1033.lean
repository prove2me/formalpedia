-- Prove2me | Theorems.hex_1f.hex_2f.Thm_TCS500_Atlas_TCS1033
-- name    : TCS500.Atlas.TCS1033
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:35.551642+00:00
-- url     : https://prove2.me/theorems/1f2fed7c-e9d1-5b00-9e6e-2048f654372b
-- title:
--   Polynomial testability versus distance estimation (TCS-1033)
-- statement:
--   Is every polynomially testable property of finite simple graphs also polynomially estimable in the dense graph model? Precisely, for every graph property $\mathcal P=(\mathcal P_n)_{n\ge1}$ satisfying the definitions below, does existence of a uniform randomized tester and integers $C,a\ge1$ with worst-case adjacency-query bound $Ct^a$ imply existence of a uniform randomized distance estimator and integers $D,b\ge1$ with bound $Dt^b$? The guarantees must hold for every graph order $n$, every integer $t\ge2$, and every input graph, with proximity and additive accuracy $\varepsilon=1/t$. Programs and polynomial constants may depend on $\mathcal P$, but not on $n,t$ or the input graph.
--
--   A finite simple graph on $[n]=\{1,\ldots,n\}$ is an undirected graph whose edges are unordered pairs of distinct vertices. For each integer $n\ge1$, $\mathcal P_n$ is a nonempty collection of these graphs invariant under every permutation of $[n]$. No closure under vertex or edge deletion is assumed. For $n\ge2$, define
--
--   $$
--   d(G,\mathcal P_n)=\frac{1}{\binom n2}\min_{H\in\mathcal P_n}|E(G)\mathbin{\triangle}E(H)|.
--   $$
--
--    Here $E(G)$ is the edge set and symmetric difference $\triangle$ counts each added or deleted edge once. Set $d(G,\mathcal P_1)=0$. The minimum exists because $\mathcal P_n$ is nonempty and finite. Distance lies in $[0,1]$; it is normalized by all possible unordered pairs, not by the number of present edges. A tester receives $n,t$ in binary and can query whether any chosen pair of distinct vertices is an edge. Queries may depend on previous answers and independent fair random bits. It accepts each $G\in\mathcal P_n$ with probability at least $2/3$ and rejects each $G$ with $d(G,\mathcal P_n)\ge1/t$ with probability at least $2/3$. Either answer is permitted when $0<d(G,\mathcal P_n)<1/t$. An estimator has the same input and oracle access and outputs a binary-encoded rational number $z$ such that
--
--   $$
--   \Pr\bigl[|z-d(G,\mathcal P_n)|\le1/t\bigr]\ge2/3
--   $$
--
--    on every graph, with no distance promise. Each algorithm is one finite probabilistic Turing oracle program with no advice or additional oracle. It must terminate on every execution. Local computation, storage and output length have no quantitative bound; the charged resource is the total number of adjacency queries, bounded on every input and every random execution. Each probability is over the program's random bits for the fixed input graph. The algorithm does not receive a description of $\mathcal P$: its fixed program may depend on that property. The implication asks for existence of the estimator, not a uniform meta-algorithm taking a tester's code as input. Accuracy is required at every reciprocal integer; this discretization fixes the parameter encoding without imposing a graph-size-dependent bound.
--
--   Give a complete Lean-checked proof of the stated universal implication or of its logical negation. An affirmative proof must provide the full estimator guarantees whenever the tester hypothesis holds. A negative proof must establish a property with a polynomial-query tester for which every uniform estimator fails every fixed polynomial query bound under the same model. A separation between particular algorithms, or a conversion with exponential rather than polynomial query overhead, is insufficient. This is a yes/no question about algorithms at arbitrarily small accuracy, not a request for one distance estimate at the numerical benchmark tolerance.
-- source:
--   TCS-1033, Polynomial testability versus distance estimation, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-1033. Lior Gishboliner; Asaf Shapira Polynomial Property Testing, 23 August 2025, Section 5, Definition 5.1, Theorems 5.2–5.3 and Problem 5.4, printed pp. 20–22. The source poses a stronger quantitative conversion; the inherited card selects its polynomial-testability implication. https://arxiv.org/html/2508.16878v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Interactive.lean (TCS500.Full.D.testEstimation).

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

theorem TCS500.Atlas.TCS1033 :
    TCS500.Full.D.testEstimation := by sorry
