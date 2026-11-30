-- Prove2me | Theorems.hex_47.hex_20.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_nshape_iff
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.nshape_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:40:01.420414+00:00
-- url     : https://prove2.me/theorems/47201138-2c23-42bd-a392-4263f0bd8f89
-- title:
--   Well-shaped data are exactly the data of networks
-- statement:
--   A triple $d=(V,(t_e,h_e,\alpha_e)_{e<E},(s_i,t_i)_{i<n})$ passes the shape test (that is, $V>0$, $n>0$ and all endpoints, sources and sinks are $<V$) if and only if $d=\mathrm{dataOf}(G)$ for some network game $G$ with at least one vertex and at least one player.
--
--   This identifies the instances accepted by the parser with genuine network congestion games.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem nshape_iff (d : NData) :
    nshape d = true ↔ ∃ G : Network, dataOf G = d ∧ 0 < G.vertices ∧ 0 < G.players := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
