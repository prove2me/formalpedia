-- Prove2me | Theorems.hex_45.hex_fb.Thm_LangtonsAnt_periodicChk_sound
-- name    : LangtonsAnt.periodicChk_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:20.400917+00:00
-- url     : https://prove2.me/theorems/45fb424b-8afc-58d7-a66c-f31893c93aa7
-- title:
--   Soundness of the executable level-band periodicity checker
-- statement:
--   Let $d : \mathrm{Drift}$ be one of the four diagonal highway drifts, $b : \mathrm{Block}$ a valid block summary for state $\tau$ (`b.Ok τ`), and $\mathrm{lo}, \mathrm{hi} \in \mathbb{Z}$. If `periodicChk d b lo hi = true`, then the coloring of $\tau$ is periodic with period $d.\mathrm{lvl}.u$ on every level in $[\mathrm{lo}, \mathrm{hi})$:
--
--   $$\forall z \in \mathbb{Z}^2,\; \mathrm{lo} \le d.\mathrm{lvl}.\mathrm{lev}(z) < \mathrm{hi} \implies \tau.\mathrm{col}(z) = \tau.\mathrm{col}(z - d.\mathrm{lvl}.u).$$
--
--   This certifies the coloring-periodicity preconditions needed by seam moves and crossings.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.periodicChk_sound` in `LangtonsAnt.Checker` (lines 281–298).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L281-L298

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.periodicChk_sound {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {lo hi : Int}
    (h : periodicChk d b lo hi = true) :
    ∀ z, lo ≤ d.lvl.lev z → d.lvl.lev z < hi → τ.col z = τ.col (z - d.lvl.u) := by sorry
