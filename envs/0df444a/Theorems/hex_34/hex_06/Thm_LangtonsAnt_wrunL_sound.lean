-- Prove2me | Theorems.hex_34.hex_06.Thm_LangtonsAnt_wrunL_sound
-- name    : LangtonsAnt.wrunL_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.278676+00:00
-- url     : https://prove2.me/theorems/34060987-719f-551b-8542-55b2df9d070b
-- title:
--   Soundness of $n$-step traced execution in the $512 \times 512$ byte window
-- statement:
--   Let $o : \mathrm{Cell}$ be a window corner. For every step count $n \in \mathbb{N}$, byte array $g : \mathrm{ByteArray}$, coordinates $x, y \in \mathbb{Z}$, heading $d : \mathrm{Dir}$, and outputs $((g', p', d'), ps)$ with $\mathrm{wrunL}\;o\;n\;g\;x\;y\;d = \mathrm{some}\;((g', p', d'), ps)$, the resulting state and recorded trajectory match the abstract semantics:
--
--   $$\mathrm{wabs}\;o\;g'\;p'\;d' = \mathrm{run}\;n\;(\mathrm{wabs}\;o\;g\;\langle x, y \rangle\;d) \;\land\; ps = \mathrm{posList}\;n\;(\mathrm{wabs}\;o\;g\;\langle x, y \rangle\;d).$$
--
--   This certifies multi-step traced runs inside the $512 \times 512$ window when checking highway certificates.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 287–350).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L287-L350

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.wrunL_sound (o : Cell) : ∀ (n : Nat) (g : ByteArray) (x y : Int) (d : Dir) (g' : ByteArray) (p' : Cell)
    (d' : Dir) (ps : List Cell), wrunL o n g x y d = some ((g', p', d'), ps) →
      wabs o g' p' d' = run n (wabs o g ⟨x, y⟩ d) ∧ ps = posList n (wabs o g ⟨x, y⟩ d) := by sorry
