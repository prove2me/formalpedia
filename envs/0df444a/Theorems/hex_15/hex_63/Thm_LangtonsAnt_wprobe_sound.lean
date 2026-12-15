-- Prove2me | Theorems.hex_15.hex_63.Thm_LangtonsAnt_wprobe_sound
-- name    : LangtonsAnt.wprobe_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:54.949716+00:00
-- url     : https://prove2.me/theorems/1563dbb8-6535-548e-9ad2-f54f7df1d506
-- title:
--   Soundness of probing a new black cell in the $512 \times 512$ walk window
-- statement:
--   Let $o : \mathrm{Cell}$, $g : \mathrm{ByteArray}$, $b : \mathrm{Bound}$, and $c : \mathrm{CSt}$ satisfy the $512 \times 512$ window invariant $\mathrm{WOk}\;o\;g\;b\;c$. If $\mathrm{wprobe}\;o\;g\;b\;c.\mathrm{pos}\;c.\mathrm{dir} = \mathrm{true}$, then the state with $c.\mathrm{pos}$ marked black reaches a highway certificate after some number of $P$-step blocks:
--
--   $$\exists (w : \mathrm{Drift})\;(D : \mathbb{N})\;(R : \mathrm{Cell} \to \mathrm{Prop}),\; \mathrm{HighwayCert}\;P\;w.\mathrm{vec}\;R\;(\mathrm{run}\;(P \cdot D)\;(c.\mathrm{withBlack}\;c.\mathrm{pos}).\mathrm{abs}).$$
--
--   This certifies fast in-window probing of newly encountered third black cells during near-contact walks.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 677–721).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L677-L721

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.wprobe_sound {o : Cell} {g : ByteArray} {b : Bound} {c : CSt} (hok : WOk o g b c)
    (h : wprobe o g b c.pos c.dir = true) :
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) (c.withBlack c.pos).abs) := by sorry
