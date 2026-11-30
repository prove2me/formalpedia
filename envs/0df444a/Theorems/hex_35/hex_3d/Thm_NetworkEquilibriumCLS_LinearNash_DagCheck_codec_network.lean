-- Prove2me | Theorems.hex_35.hex_3d.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_codec_network
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.codec_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:16:31.206141+00:00
-- url     : https://prove2.me/theorems/353d5345-6fdb-5c12-bd36-e82d483d71a6
-- title:
--   Parsing a network encoding returns its data
-- statement:
--   For every linear network congestion game $G$, the list-level parser of the checker inverts the network encoding, and printing the data of $G$ reproduces the encoding:
--
--   $$\mathrm{nparse}(\mathrm{enc}(G))=\mathrm{dataOf}(G),\qquad \mathrm{nprint}(\mathrm{dataOf}(G))=\mathrm{enc}(G).$$
--
--   This is the codec half of the correctness of the polynomial-time checker for network equilibria.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem codec_network (G : Network) :
    nparse (encNetwork G) = dataOf G ∧ nprint (dataOf G) = encNetwork G := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
