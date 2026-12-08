-- Prove2me | Theorems.hex_39.hex_23.Thm_TCS500_Atlas_TCS7218
-- name    : TCS500.Atlas.TCS7218
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:55.178477+00:00
-- url     : https://prove2.me/theorems/39235571-05d3-58b0-b5e4-f61cc3417dd8
-- title:
--   List edge-coloring conjecture (TCS-7218)
-- statement:
--   For every finite loopless multigraph G and every assignment L of finite sets of colors to its edges with $|L(e)|\ge \chi ' (G)$ for every edge e, does there exist a proper edge coloring c with $c(e)\in L(e)$ for every e? Equivalently, is $\chi ' _{\ell}(G)=\chi ' (G)$ for every such G?
--
--   A finite loopless multigraph consists of finite sets V and E and a map $\partial$ assigning to each edge $e\in E a$ two-element subset $\partial e\subseteq V$. Distinct edges may have the same endpoints and are still distinct objects. Two distinct edges are adjacent if their endpoint sets intersect. A proper edge coloring assigns different colors to any two adjacent edges. For an integer $k\ge 0$ let $[k]=\{1,\ldots ,k\}$, with [0] empty; $\chi ' (G)$, the chromatic index, is the least k admitting a proper map $E\to [k]$. A list assignment is a function $e\mapsto L(e)$ where each $L(e)$ is a finite subset of the positive integers, used only as distinct color names. Lists may differ, overlap arbitrarily and have an arbitrarily large finite union. The list chromatic index $\chi ' _{\ell}(G)$ is the least $k\ge 0$ such that every assignment with $|L(e)|\ge k$ admits a proper edge coloring from those lists. Both indices are zero when E is empty and are at most |E| otherwise; hence these minima exist. Requiring lists of exactly k colors is equivalent, since larger lists can be restricted to k colors. Any finite collection of abstract colors can be renamed by distinct positive integers without changing feasibility. Isolated vertices, disconnected graphs and arbitrary parallel-edge multiplicities are allowed. The maximum degree $\Delta$ counts edges incident with a vertex, including parallel copies separately, and is zero for an empty vertex set. The target concerns existence, with no required algorithm, running time or bound on color-name bit lengths.
--
--   Prove the stated universal list-colorability assertion, or refute it. A finite counterexample can specify a multigraph with ordinary chromatic index k and lists of k colors on every edge, together with a proof that no proper coloring from those lists exists. Equality only up to a vanishing relative error, a result for a restricted graph class, or successful coloring of selected list assignments does not resolve the universal claim.
-- source:
--   TCS-7218, List edge-coloring conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7218. Fred Galvin The list chromatic index of a bipartite multigraph, Journal of Combinatorial Theory, Series B 63(1), January 1995, pp. 153–158. Publisher-indexed abstract states equality with chromatic index and maximum degree for bipartite multigraphs; full publisher text was inaccessible. https://doi.org/10.1006/jctb.1995.1011. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Graphs.lean (Atlas500.GroupC.TCS7218).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7218 :
    Atlas500.GroupC.TCS7218 := by sorry
