-- Prove2me | Theorems.hex_0d.hex_f8.Thm_LangtonsAnt_OnHighway_of_rotS
-- name    : LangtonsAnt.OnHighway.of_rotS
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:53.520316+00:00
-- url     : https://prove2.me/theorems/0df8f12c-1608-51f2-9f61-dbcf6e86ed87
-- title:
--   Invariance of `OnHighway` under quarter-turn rotation
-- statement:
--   Let $\sigma$ be any state of Langton's ant on $\mathbb{Z}^2$, and let $\mathrm{rotS}\; \sigma$ be its $90^\circ$ clockwise quarter-turn rotation (mapping cell $(x, y)$ to $(y, -x)$ and heading $d$ to $d.\mathrm{right}$). If $\mathrm{OnHighway}\; (\mathrm{rotS}\; \sigma)$ holds, then $\mathrm{OnHighway}\; \sigma$ holds:
--
--   $$\mathrm{OnHighway}\; (\mathrm{rotS}\; \sigma) \implies \mathrm{OnHighway}\; \sigma.$$
--
--   This rotational symmetry allows any initial heading (west, south, or east) to be rotated to north when proving highway reachability.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.OnHighway.of_rotS` in module `LangtonsAnt.Symmetry` (lines 87–99).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Symmetry.lean#L87-L99

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry
open LangtonsAnt

theorem LangtonsAnt.OnHighway.of_rotS {σ : State} (h : OnHighway (rotS σ)) : OnHighway σ := by sorry
