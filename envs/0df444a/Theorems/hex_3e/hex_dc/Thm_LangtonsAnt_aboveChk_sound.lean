-- Prove2me | Theorems.hex_3e.hex_dc.Thm_LangtonsAnt_aboveChk_sound
-- name    : LangtonsAnt.aboveChk_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:35.64378+00:00
-- url     : https://prove2.me/theorems/3edc88c6-ef42-51d3-8537-254cbeab105b
-- title:
--   Soundness of checking that a highway half-strip lies at or above a seam
-- statement:
--   Let $d, w : \mathrm{Drift}$, $r : \mathrm{Strip}$, and $s \in \mathbb{Z}$. If `aboveChk d w r s = true`, then every cell in the $w$-half-strip $r$ has $d$-level at least $s$:
--
--   $$\forall z \in \mathbb{Z}^2,\; \mathrm{inStrip}(w, r, z) = \mathrm{true} \implies s \le d.\mathrm{lvl}.\mathrm{lev}(z).$$
--
--   This certifies the high-side region hypothesis needed to transfer a final highway certificate across stretched corridors.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.aboveChk_sound` in `LangtonsAnt.Checker` (lines 517–527).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L517-L527

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.aboveChk_sound {d w : Drift} {r : Strip} {s : Int} (h : aboveChk d w r s = true) :
    ∀ z, inStrip w r z = true → s ≤ d.lvl.lev z := by sorry
