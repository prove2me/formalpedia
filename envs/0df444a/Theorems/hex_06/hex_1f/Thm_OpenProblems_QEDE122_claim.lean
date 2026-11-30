-- Prove2me | Theorems.hex_06.hex_1f.Thm_OpenProblems_QEDE122_claim
-- name    : OpenProblems.QEDE122.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:46.543305+00:00
-- url     : https://prove2.me/theorems/061f9494-2150-4157-a689-f56697a34c62
-- title:
--   The domination game 3/5 bound for all isolate-free graphs
-- statement:
--   For a finite graph $G$ on $n$ vertices with no isolated vertex, let $\gamma_g(G)$ be the number of moves under optimal play: players alternately choose a vertex $v$ with $N[v]\not\subseteq N[S]$, where $S$ is the set of vertices chosen so far; Dominator moves first and minimizes the length, Staller maximizes it, and the game ends when $N[S]=V(G)$. Prove or disprove $\gamma_g(G)\le 3n/5$. Best known: $\gamma_g(G)\le 5n/8$.
-- source:
--   QED open problem QED-E122, https://floration.github.io/QED/#QED-E122

import Mathlib
import Definitions.hex_3c.hex_2f.Def_QED_E122

namespace OpenProblems.QEDE122
theorem claim : Claim := by sorry
end OpenProblems.QEDE122
