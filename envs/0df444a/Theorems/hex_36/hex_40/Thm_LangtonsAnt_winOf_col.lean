-- Prove2me | Theorems.hex_36.hex_40.Thm_LangtonsAnt_winOf_col
-- name    : LangtonsAnt.winOf_col
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:55.225784+00:00
-- url     : https://prove2.me/theorems/364051ac-d262-55c5-adb1-a54fbc030794
-- title:
--   Coloring equivalence between a hash-set state and its $512 \times 512$ byte window
-- statement:
--   Let $o : \mathrm{Cell}$ and $c : \mathrm{CSt}$. If the materialized $512 \times 512$ byte window $\mathrm{winOf}\;o\;c$ is nonempty ($(\mathrm{winOf}\;o\;c).\mathrm{size} \ne 0$), then its decoded coloring matches $c.\mathrm{black}$ everywhere on $\mathbb{Z}^2$:
--
--   $$\forall z : \mathrm{Cell},\quad \mathrm{wcol}\;o\;(\mathrm{winOf}\;o\;c)\;z = c.\mathrm{black.contains}\;z.$$
--
--   This validates translating a hash-set checker state into a $512 \times 512$ byte array before running windowed search or walks.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 840–852).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L840-L852

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.winOf_col {o : Cell} {c : CSt} (hs : (winOf o c).size ≠ 0) (z : Cell) :
    wcol o (winOf o c) z = c.black.contains z := by sorry
