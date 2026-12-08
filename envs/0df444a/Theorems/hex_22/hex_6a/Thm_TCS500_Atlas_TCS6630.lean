-- Prove2me | Theorems.hex_22.hex_6a.Thm_TCS500_Atlas_TCS6630
-- name    : TCS500.Atlas.TCS6630
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:09.215657+00:00
-- url     : https://prove2.me/theorems/226a9272-f583-51df-a791-437df0c78858
-- title:
--   Effective classification of polynomially testable hereditary graph properties (TCS-6630)
-- statement:
--   Does there exist a deterministic Turing machine that, on input a finite list $\mathcal F$ of finite simple graphs, always halts and correctly decides whether $\mathcal F$ has the polynomial sampling property below? The input is the finite list of forbidden induced patterns. No running-time bound is imposed on this classification algorithm. The constants in the sampling property may depend on the whole fixed list, but must hold simultaneously at every graph order and proximity parameter.
--
--   A finite simple graph is an undirected graph with no loops or multiple edges. Write $[n]=\{1,\ldots,n\}$, with $[0]=\varnothing$. A valid input list $\mathcal F=(F_1,\ldots,F_r)$, $r\ge0$, is encoded by the orders and full Boolean adjacency matrices of its members on $[|V(F_i)|]$; the matrices are symmetric with zero diagonal. Integer orders and list lengths are binary encoded with delimiters. Repeated graphs and the graph of order zero are allowed. For $n\ge1$, let $\mathcal P_{\mathcal F,n}$ consist of all graphs on $[n]$ with no induced copy of any $F_i$. An induced copy of $F_i$ is an injection $\phi:V(F_i)\to[n]$ such that for every distinct $u,v$, $\{u,v\}\in E(F_i)$ if and only if $\{\phi(u),\phi(v)\}\in E(G)$. For a graph $G$ on $[n]$, define
--
--   $$
--   d_{\mathcal F}(G)=\frac{1}{n^2}\min_{H\in\mathcal P_{\mathcal F,n}}|E(G)\mathbin{\triangle}E(H)|
--   $$
--
--    when the set is nonempty, and $d_{\mathcal F}(G)=+\infty$ otherwise. Symmetric difference counts each added or deleted undirected edge once. A graph is $\varepsilon$-far if $d_{\mathcal F}(G)>\varepsilon$, with strict inequality. For an integer $s\ge1$, the canonical sampling test chooses a uniformly random subset $S\subseteq[n]$ of size $\min\{n,s\}$, queries all $\binom{|S|}{2}$ adjacency bits within it, and rejects exactly when $G[S]$ contains an induced member of $\mathcal F$. Local sampling and finite pattern checking are not charged as adjacency queries. The polynomial sampling property means that there exist integers $C,a\ge1$ such that for every rational $\varepsilon\in(0,1)$, every $n\ge1$, and every $\varepsilon$-far graph $G$, this test with $s=\lceil C\varepsilon^{-a}\rceil$ rejects with probability at least $2/3$. Probability is solely over the uniform subset. For every member of $\mathcal P_{\mathcal F,n}$, the test accepts with probability one. There is no extra promise on the host graph. The empty forbidden list defines all graphs; if the list contains the order-zero graph, every test rejects since the empty induced copy exists in every sample. These conventions also specify empty property classes at individual orders. The classifier takes only $\mathcal F$, not $n,\varepsilon,C$ or $a$, and need not output the constants. It is one finite program with no advice or oracle, required to output YES exactly for lists with the sampling property and NO for all other valid lists. It may reject malformed encodings; it must halt on every input string.
--
--   Provide a complete Lean-checked proof that such a total classifier exists, or a complete Lean-checked proof that no such classifier exists. The affirmative answer must establish termination and both directions of correctness on every finite forbidden list. The negative answer must rule out every deterministic Turing program as a total correct classifier. An equivalent condition that still quantifies over unbounded host graphs and all accuracy parameters is not by itself a decision algorithm. Proving polynomial testability for one family or a finite collection of families does not meet the universal classification target.
-- source:
--   TCS-6630, Effective classification of polynomially testable hereditary graph properties, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6630. Lior Gishboliner; Asaf Shapira Polynomial Property Testing, 23 August 2025, Section 3.3, Theorem 3.13 and Problem 3.14, printed pp. 16–17; Conjecture 3.6, p. 13. Structural classification is the source question; the effective decidability target is the inherited editorial specification, not a theorem or conjecture attributed verbatim to the survey. https://arxiv.org/html/2508.16878v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/GraphTargets.lean (TCS500.Full.D.hereditaryClassifier).

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

theorem TCS500.Atlas.TCS6630 :
    TCS500.Full.D.hereditaryClassifier := by sorry
