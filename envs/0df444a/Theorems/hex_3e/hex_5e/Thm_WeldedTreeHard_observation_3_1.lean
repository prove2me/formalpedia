-- Prove2me | Theorems.hex_3e.hex_5e.Thm_WeldedTreeHard_observation_3_1
-- name    : WeldedTreeHard.observation_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:51.010149+00:00
-- url     : https://prove2.me/theorems/3e5ecd33-76bd-5cc0-8d91-e63686c3b694
-- title:
--   Observation 3.1 — every welded tree G_n has a proper edge coloring with three colors
-- statement:
--   For every even $n$ and every welded tree $G_n$ (two binary trees whose leaves are joined by one bipartite cycle) there is a proper edge coloring $Color:E_n\to C=\{\alpha,\beta,\gamma\}$.
--
--   Differences from the source:
--   - encoding: G_n → a published WeldedInstance whose weld satisfies IsWeld; C = Fin 3; properness of the instance with its coloring replaced by Color; reason: same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Observation 3.1 (Edge coloring G_n), p. 12

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Observation 3.1** (Edge coloring `G_n`; Miloschewsky–Podder, arXiv:2609.20651v1, Observation 3.1,
p. 12). For any `G_n`, there exists a proper edge coloring `Color : E_n → C`.

**Formalization Note.** `G_n` is any welded tree of even height `n` (Section 3.1): two binary trees on the
structural indices whose leaves are joined by one bipartite cycle (the published `WeldedInstance.IsWeld`
on the weld edges); `C` has three colors (`Fin 3`); the conclusion is the published `IsProperColoring` of
the instance with the coloring replaced by `Color`. -/
theorem observation_3_1 (n : ℕ) (hn : Even n) (G : WeldedInstance n) (hW : G.IsWeld) :
    ∃ Color : Edge → Fin 3, ({ G with color := Color } : WeldedInstance n).IsProperColoring := by sorry

end WeldedTreeHard
