-- Prove2me | Theorems.hex_39.hex_44.Thm_NetworkEquilibriumCLS_LinearNash_dag_to_network
-- name    : NetworkEquilibriumCLS.LinearNash.dag_to_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:43:53.256584+00:00
-- url     : https://prove2.me/theorems/3944e226-e965-487a-8e4c-d372820d8fbd
-- title:
--   The DAG restriction reduces to general network congestion Nash
-- statement:
--   For every exponent $k\in\mathbb N$, the length-bounded acyclic problem reduces to the length-bounded general problem:
--
--   $$\mathrm{bounded}_k(S_{\mathrm{DAG}})\ \le_p\ \mathrm{bounded}_k(S_{\mathrm{net}}).$$
--
--   Here $S_{\mathrm{net}}$ is exact Nash equilibrium search in linear network congestion games and $S_{\mathrm{DAG}}$ its restriction to acyclic networks without parallel edges; $\mathrm{bounded}_k$ keeps only answers $y$ with $|y|\le(|x|+1)^k+k$. The reduction is the identity on instances, and the decoder returns the answer unchanged, since both problems have the same answer relation.
--
--   This inclusion step transfers CLS-hardness from the DAG restriction to the general problem and CLS membership from the general problem to the DAG restriction in Theorem 5.1.
--
--   **Formalization Note** The decoder reads the answer part of the tagged pair `x # y`; both maps run on Cook's one-tape machines in polynomial time.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Theorem 5.1 (p.14): the statement covers both the general and the acyclic problem

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem dag_to_network (k : ℕ) :
    SearchReduces (bounded dagSearch k) (bounded networkSearch k) := by sorry

end NetworkEquilibriumCLS.LinearNash
