-- Prove2me | Theorems.hex_39.hex_d9.Thm_OpenProblems_QEDM106_claim
-- name    : OpenProblems.QEDM106.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:05.333137+00:00
-- url     : https://prove2.me/theorems/39d90abf-0cfa-4d95-b631-958afcd792f0
-- title:
--   Beat the 4-cycle lower bound for cube-free graphs
-- statement:
--   Let $\mathrm{ex}(n,Q_3)$ be the maximum number of edges in an $n$-vertex simple graph with no subgraph isomorphic to the cube $Q_3$. Known: $(\tfrac12+o(1))n^{3/2}\le \mathrm{ex}(n,Q_3)= O(n^{8/5})$. Decide whether $\liminf_{n\to\infty}\dfrac{\log \mathrm{ex}(n,Q_3)}{\log n}>\dfrac32$, i.e. whether there is $\varepsilon>0$ with $\mathrm{ex}(n,Q_3)\ge n^{3/2+\varepsilon}$ for all large $n$. (Erdos conjectured the stronger $\mathrm{ex}(n,Q_3)=\Theta(n^{8/5})$.)
-- source:
--   QED open problem QED-M106, https://floration.github.io/QED/#QED-M106

import Mathlib
import Definitions.hex_7a.hex_86.Def_QED_M106

namespace OpenProblems.QEDM106
theorem claim : Claim := by sorry
end OpenProblems.QEDM106
