-- Prove2me | Theorems.hex_02.hex_ff.Thm_LangtonsAnt_wsingle_sound
-- name    : LangtonsAnt.wsingle_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:55.334773+00:00
-- url     : https://prove2.me/theorems/02ffc3e6-45fd-5755-93f7-002627276cd4
-- title:
--   Soundness of centered $512 \times 512$ windowed single-state highway search
-- statement:
--   Let $c : \mathrm{CSt}$ be a computable state. If $\mathrm{wsingle}\;c = \mathrm{true}$, then $c.\mathrm{abs}$ reaches a highway certificate after some number of $P$-step blocks:
--
--   $$\exists (w : \mathrm{Drift})\;(D : \mathbb{N})\;(R : \mathrm{Cell} \to \mathrm{Prop}),\; \mathrm{HighwayCert}\;P\;w.\mathrm{vec}\;R\;(\mathrm{run}\;(P \cdot D)\;c.\mathrm{abs}).$$
--
--   This certifies single-state highway search executed in a $512 \times 512$ window centered on the state's bounding box.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 890–906).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L890-L906

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.wsingle_sound {c : CSt} (h : wsingle c = true) :
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) c.abs) := by sorry
