-- Prove2me | Theorems.hex_17.hex_62.Thm_LangtonsAnt_cstep_contains
-- name    : LangtonsAnt.cstep_contains
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:45.589126+00:00
-- url     : https://prove2.me/theorems/1762e23e-ba35-5020-b15a-173cba36cd4e
-- title:
--   Hash-set membership update for one computable ant step
-- statement:
--   For every computable state $c : \mathrm{CSt}$ and cell $z : \mathrm{Cell}$, membership in the updated black-cell hash set $(\mathrm{cstep}\;c).\mathrm{black}$ satisfies
--
--   $$(\mathrm{cstep}\;c).\mathrm{black.contains}\;z = \mathrm{if}\; z = c.\mathrm{pos} \;\mathrm{then}\; !c.\mathrm{black.contains}\;z \;\mathrm{else}\; c.\mathrm{black.contains}\;z.$$
--
--   This aligns single-step hash-set transitions with byte toggles when preserving correspondence between a walk's hash set and its byte-array window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 636–639).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L636-L639

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.cstep_contains (c : CSt) (z : Cell) :
    (cstep c).black.contains z = if z = c.pos then !c.black.contains z else c.black.contains z := by sorry
