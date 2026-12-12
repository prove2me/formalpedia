-- Prove2me | Theorems.hex_03.hex_81.Thm_Ning2026AFK_thm_3
-- name    : Ning2026AFK.thm_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:13:25.987214+00:00
-- url     : https://prove2.me/theorems/0381e850-61a4-5820-b36f-68930e19b14d
-- title:
--   Theorem 3: graphs with no nontrivial 6-divisible subgraph
-- statement:
--   For every $t\ge1$ there exist a loopless multigraph of order $44t+1$ and size $221t$, a simple graph of order $471t+1$ and size $2356t$, and a simple bipartite graph of order $547t+1$ and size $2736t$, none with a nontrivial 6-divisible subgraph.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Theorem 3

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem thm_3 (t : ℕ) (ht : 1 ≤ t) :
    (∃ G : LMG (44 * t + 1) (221 * t), ¬ G.HasDivSubgraph 6) ∧
      (∃ G : SimpleGraph (Fin (471 * t + 1)), G.edgeSet.ncard = 2356 * t ∧
        ¬ SimpleHasDivSubgraph G 6) ∧
      (∃ G : SimpleGraph (Fin (547 * t + 1)), G.Colorable 2 ∧ G.edgeSet.ncard = 2736 * t ∧
        ¬ SimpleHasDivSubgraph G 6) := by sorry

end Ning2026AFK
