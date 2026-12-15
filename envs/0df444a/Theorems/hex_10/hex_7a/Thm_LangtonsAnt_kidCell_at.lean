-- Prove2me | Theorems.hex_10.hex_7a.Thm_LangtonsAnt_kidCell_at
-- name    : LangtonsAnt.kidCell_at
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:39.485889+00:00
-- url     : https://prove2.me/theorems/107af385-49fc-5165-9d06-35857b6e7e26
-- title:
--   Realization of a visited-cell entry as the child box cell
-- statement:
--   Let $ns \in \mathbb{N}$ and let $e : \mathrm{Entry}$ satisfy $e.\mathrm{idsOk}\;ns = \mathrm{true}$ (all inner stretches, outer stretches, and any range-bounding stretch index of $e$ lie strictly below $ns$). For every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$ and every index $j \in \mathbb{N}$ satisfying $e.\mathrm{range.ok}\;\nu\;j$,
--
--   $$\mathrm{bcellAt}\;(\mathrm{kidNu}\;ns\;e\;\nu\;j)\;(\mathrm{kidCell}\;ns\;e) = e.\mathrm{at}\;\nu\;j.$$
--
--   This guarantees that every visited cell described by a guard entry is attained by the newly added cell of its child box across all four range kinds (point, unbounded highway, below, and up-to).
--
--   **Formalization Note.** Formalized in `LangtonsAnt.KidsParam` (lines 285–321).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/KidsParam.lean#L285-L321

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
open LangtonsAnt

theorem LangtonsAnt.kidCell_at {ns : Nat} {e : Entry} (h : e.idsOk ns = true) (ν : Nat → Nat) (j : Nat)
    (hj : e.range.ok ν j) : bcellAt (kidNu ns e ν j) (kidCell ns e) = e.at ν j := by sorry
