-- Prove2me | Theorems.hex_3d.hex_84.Thm_LangtonsAnt_pos_cons
-- name    : LangtonsAnt.pos_cons
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.724604+00:00
-- url     : https://prove2.me/theorems/3d84bfc4-c118-51da-b132-c8d054e6a245
-- title:
--   Trajectory agreement before first contact with an added black cell
-- statement:
--   Let $z \in \mathbb{Z}^2$, $\zeta : \mathrm{List}\; \mathrm{Cell}$, and $t \in \mathbb{N}$, and suppose the ant starting from `ofCells ζ` does not stand on $z$ at any step strictly before $t$:
--
--   $$\forall s < t,\quad \bigl(\mathrm{run}\; s\; (\mathrm{ofCells}\; \zeta)\bigr).\mathrm{pos} \ne z.$$
--
--   Then for every step $s \le t$, the ant starting from `ofCells (z :: ζ)` occupies the exact same cell as the ant starting from `ofCells ζ`:
--
--   $$\forall s \le t, \quad \bigl(\mathrm{run}\; s\; (\mathrm{ofCells}\; (z :: \zeta))\bigr).\mathrm{pos} = \bigl(\mathrm{run}\; s\; (\mathrm{ofCells}\; \zeta)\bigr).\mathrm{pos}.$$
--
--   This first-contact invariance justifies simulating a parent state up to the first visit of a new cell $z$ before branching.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.pos_cons` in module `LangtonsAnt.ChainClosure` (lines 64–69).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ChainClosure.lean#L64-L69

import Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure
open LangtonsAnt

theorem LangtonsAnt.pos_cons {z : Cell} {ζ : List Cell} {t : Nat}
    (h : ∀ s, s < t → (run s (ofCells ζ)).pos ≠ z) :
    ∀ s, s ≤ t → (run s (ofCells (z :: ζ))).pos = (run s (ofCells ζ)).pos := by sorry
