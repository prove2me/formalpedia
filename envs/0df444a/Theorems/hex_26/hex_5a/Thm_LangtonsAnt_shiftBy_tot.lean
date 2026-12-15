-- Prove2me | Theorems.hex_26.hex_5a.Thm_LangtonsAnt_shiftBy_tot
-- name    : LangtonsAnt.shiftBy_tot
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:25.146638+00:00
-- url     : https://prove2.me/theorems/265a9f39-d18d-5dca-af14-6b5608a9ed0f
-- title:
--   Decomposition of iterated stretch shifts into base plus total displacement
-- statement:
--   For every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$, list of stretch pairs $l : \mathrm{List}\;(\mathbb{N} \times \mathrm{SDrift})$, and cell $z : \mathrm{Cell}$,
--
--   $$\mathrm{shiftBy}\;\nu\;l\;z = z + \mathrm{tot}\;\nu\;l,$$
--
--   where $\mathrm{tot}\;\nu\;l$ sums $\mathrm{Cell.nsmul}\;(\nu\;i)\;d.\mathrm{vec}$ over $(i, d) \in l$.
--
--   This separates a base lattice cell from its accumulated stretch displacement when translating guard entries into parametric box cells.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.KidsParam` (lines 153–158).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/KidsParam.lean#L153-L158

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
open LangtonsAnt

theorem LangtonsAnt.shiftBy_tot (ν : Nat → Nat) : ∀ (l : List (Nat × SDrift)) (z : Cell), shiftBy ν l z = z + tot ν l := by sorry
