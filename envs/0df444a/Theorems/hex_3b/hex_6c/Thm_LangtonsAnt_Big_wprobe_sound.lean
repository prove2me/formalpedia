-- Prove2me | Theorems.hex_3b.hex_6c.Thm_LangtonsAnt_Big_wprobe_sound
-- name    : LangtonsAnt.Big.wprobe_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:58.490758+00:00
-- url     : https://prove2.me/theorems/3b6c8328-b83b-5833-8aaa-1df033b3f10f
-- title:
--   Soundness of probing a new black cell in the $1024 \times 1024$ walk window
-- statement:
--   Let $o : \mathrm{Cell}$, $g : \mathrm{ByteArray}$, $b : \mathrm{Bound}$, and $c : \mathrm{CSt}$ satisfy the $1024 \times 1024$ window invariant $\mathrm{Big.WOk}\;o\;g\;b\;c$. If $\mathrm{Big.wprobe}\;o\;g\;b\;c.\mathrm{pos}\;c.\mathrm{dir} = \mathrm{true}$, then
--
--   $$\exists (w : \mathrm{Drift})\;(D : \mathbb{N})\;(R : \mathrm{Cell} \to \mathrm{Prop}),\; \mathrm{HighwayCert}\;P\;w.\mathrm{vec}\;R\;(\mathrm{run}\;(P \cdot D)\;(c.\mathrm{withBlack}\;c.\mathrm{pos}).\mathrm{abs}).$$
--
--   This certifies probing newly contacted third black cells inside a copy of the $1024 \times 1024$ walk window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 538–582).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L538-L582

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.wprobe_sound {o : Cell} {g : ByteArray} {b : Bound} {c : CSt} (hok : WOk o g b c)
    (h : wprobe o g b c.pos c.dir = true) :
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) (c.withBlack c.pos).abs) := by sorry
