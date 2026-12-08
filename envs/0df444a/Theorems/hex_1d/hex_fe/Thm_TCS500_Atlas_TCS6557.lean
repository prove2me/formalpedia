-- Prove2me | Theorems.hex_1d.hex_fe.Thm_TCS500_Atlas_TCS6557
-- name    : TCS500.Atlas.TCS6557
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:54.366348+00:00
-- url     : https://prove2.me/theorems/1dfe1178-c1dd-5f31-a258-454dfd099b1d
-- title:
--   Explicit superconstant lower bounds in the congested clique (TCS-6557)
-- statement:
--   Does there exist a Boolean predicate $P$ of finite simple undirected graphs on $[n]$, decidable from the full adjacency matrix by one deterministic polynomial-time algorithm, such that every uniform deterministic unicast congested-clique algorithm computing $P$ has worst-case round complexity $R_{A}(n)=\omega (1)$? Only node 1 is required to output the decision bit, and the input, bandwidth and limiting convention are fixed below.
--
--   For each $n\ge 2$, the communication network is the complete graph on processors $1,\ldots ,n$. The input is a separate simple undirected graph G on the same labeled vertex set. Initially processor v knows n, its identifier v and the $n- 1$ adjacency bits for edges incident to v in G. No other input or certificate is supplied. In a synchronous round every processor performs a finite, otherwise unrestricted amount of local deterministic computation and sends a separate message of at most $\operatorname{ceil}(\log _{2} n)$ bits to each other processor; all messages arrive before the next round. Local memory is unrestricted. All processors execute one fixed finite algorithm with their identifiers and n as inputs; no nonuniform advice, randomness, oracle or free communication is allowed. The cost counts communication rounds only, not local computation. Node 1 must halt with $P(G)$ on every input; requiring all nodes to receive this one bit changes the cost by at most one round. $R_{A}(n)$ is the maximum number of rounds until node 1 outputs, over all n-vertex input graphs. The statement $R_{A}(n)=\omega (1)$ means that for every integer $B\ge 1$ there is N such that $R_{A}(n)>B$ for every $n\ge N$; it is stronger than a lower bound at only infinitely many sizes. The chosen predicate may depend on vertex labels, as in Korhonen–Suomela’s graph-language model. “Explicit” is fixed by the source proposal’s centralized polynomial-time condition: one deterministic Turing machine computes P on every adjacency matrix within $C(n+1)^{k}$ steps for constants C,k independent of n. There is no polynomial bound imposed on processors’ local work. A constant multiple of log n message bits can be simulated by a constant factor more rounds and does not change the $\omega (1)$ target.
--
--   A positive resolution gives a single graph predicate with a proved centralized polynomial-time decision procedure and proves the displayed $\omega (1)$ lower bound against every correct uniform deterministic protocol in the specified model. A negative resolution proves the logical negation of that existence statement. A two-round lower bound, a lower bound for broadcast messages or restricted local computation, or a hard predicate without the centralized polynomial-time guarantee does not settle the target.
-- source:
--   TCS-6557, Explicit superconstant lower bounds in the congested clique, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6557. Andrew Drucker, Fabian Kuhn and Rotem Oshman On the Power of the Congested Clique Model, PODC 2014, DOI 10.1145/2611462.2611493. Full introduction and circuit-simulation discussion: unicast versus broadcast, logarithmic bandwidth and explicit-lower-bound barriers. https://people.csail.mit.edu/andyd/cong_clique_podc14.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Network.lean (AtlasA.TCS6557).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS6557 :
    AtlasA.TCS6557 := by sorry
