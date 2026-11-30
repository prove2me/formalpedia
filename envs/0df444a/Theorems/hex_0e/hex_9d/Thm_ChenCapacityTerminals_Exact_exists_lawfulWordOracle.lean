-- Prove2me | Theorems.hex_0e.hex_9d.Thm_ChenCapacityTerminals_Exact_exists_lawfulWordOracle
-- name    : ChenCapacityTerminals.Exact.exists_lawfulWordOracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:27:10.739028+00:00
-- url     : https://prove2.me/theorems/0e9d2034-4397-4f31-ad9f-4c4fd789b0ae
-- title:
--   Integral max-flow / min-cut answers exist for every integral fixed-pair query
-- statement:
--   There is an oracle $O$ that answers every valid integral fixed-pair query correctly.
--
--   Let $Q=(H,s,t)$ be a query on the vertices $\{0,\dots,n-1\}$ with distinct source $s$ and sink $t$, and a list of arc records $(u_i,v_i,c_i)$ with natural capacities $c_i\in\mathbb N$, where parallel arcs and loops are allowed. Then $O(Q)$ consists of
--
--   1. a flow $f\in\mathbb N^{|E(H)|}$, indexed by arc positions, with $0\le f_i\le c_i$, conservation at every vertex other than $s,t$, and
--   2. a sink shore $X$ with $t\in X$, $s\notin X$,
--
--   such that the net outflow of $f$ at the source equals the cut value of $X$:
--
--   $$
--   \sum_{i:\,u_i=s} f_i-\sum_{i:\,v_i=s} f_i\;=\;\sum_{i:\,u_i\notin X,\ v_i\in X} c_i .
--   $$
--
--   By weak duality, $f$ is then an integral maximum flow and $X$ is a minimum $s$–$t$ sink side.
--
--   This is the existence of a lawful word oracle. Every fixed-pair call made by the word-RAM reduction of Theorem 1.1 is answered by such an oracle. The result is the integral form of the max-flow min-cut theorem (Ford–Fulkerson integrality theorem).
--
--   **Formalization Note** The statement is `∃ O, LawfulWordOracle O`. The answer's flow is a list of natural numbers, and correctness is `FlowCutAnswer` on the real-capacity view `Q.graph.network` of the query.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, proof of Theorem 1.1: integral maximum flows / minimum cuts answer every fixed-pair call; Ford–Fulkerson integrality theorem

import Definitions.hex_d3.hex_bb.Def_ChenCapacityTerminals_Exact_WordExecution

set_option autoImplicit false

theorem ChenCapacityTerminals.Exact.exists_lawfulWordOracle :
    ∃ O : ChenCapacityTerminals.Exact.IntegerQuery → ChenCapacityTerminals.Exact.IntegerAnswer,
      ChenCapacityTerminals.Exact.LawfulWordOracle O := by sorry
