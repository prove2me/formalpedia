-- Prove2me | Theorems.hex_04.hex_78.Thm_OpenProblems_QEDM133_claim
-- name    : OpenProblems.QEDM133.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:32.262601+00:00
-- url     : https://prove2.me/theorems/0478592f-7f2b-4435-8cf5-31f39e356533
-- title:
--   Polynomial-size linear extended formulations for stable set polytopes of perfect graphs
-- statement:
--   For a graph $G$ on $[n]$ let $M_G$ have rows indexed by cliques $K$, columns by stable sets $S$, entries $M_G(K,S)=1-|K\cap S|\ (\ge0)$. Determine whether there is a constant $C$ such that $\operatorname{rank}_+(M_G)\le n^C$ for every perfect graph $G$ on $n\ge2$ vertices. (By Yannakakis' theorem and $\mathrm{STAB}(G)=\mathrm{QSTAB}(G)$, $\operatorname{rank}_+(M_G)$ equals the linear extension complexity of $\mathrm{STAB}(G)$ up to an additive $O(n)$.) Known: $\operatorname{rank}_+(M_G)\le n^{O(\log n)}$.
-- source:
--   QED open problem QED-M133, https://floration.github.io/QED/#QED-M133

import Mathlib
import Definitions.hex_01.hex_6b.Def_QED_M133

namespace OpenProblems.QEDM133
theorem claim : Claim := by sorry
end OpenProblems.QEDM133
