-- Prove2me | Theorems.hex_3a.hex_d0.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_aparse_aprint
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.aparse_aprint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:48:54.484721+00:00
-- url     : https://prove2.me/theorems/3ad06684-ee8b-556c-812c-6e6746962e3c
-- title:
--   Parsing a sparse answer encoding is a left inverse of printing
-- statement:
--   For every list $a$ (one per player) of lists of entries $(P,p)$, where $P$ is a list of edge indices and $p\in\mathbb Q$, parsing the encoding of $a$ returns $a$:
--
--   $$\mathrm{aparse}(\mathrm{aprint}(a))=a.$$
--
--   Together with the network codec this lets the checker recover a candidate mixed profile from a bit string.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem aparse_aprint (a : AData) : aparse (aprint a) = a := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
