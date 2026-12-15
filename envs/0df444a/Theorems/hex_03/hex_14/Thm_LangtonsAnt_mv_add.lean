-- Prove2me | Theorems.hex_03.hex_14.Thm_LangtonsAnt_mv_add
-- name    : LangtonsAnt.mv_add
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:37.408546+00:00
-- url     : https://prove2.me/theorems/0314a636-c34a-5ff1-8be1-96908580d8e3
-- title:
--   Additivity of conditional drift translation on cells
-- statement:
--   For every boolean flag $f : \mathrm{Bool}$, counts $a, n \in \mathbb{N}$, drift $d : \mathrm{Drift}$, and cell $z \in \mathbb{Z}^2$, conditional translation by $(a + n)$ periods decomposes sequentially:
--
--   $$\mathrm{mv}(f, a + n, d, z) = \mathrm{mv}(f, n, d, \mathrm{mv}(f, a, d, z)),$$
--
--   where $\mathrm{mv}(\mathrm{true}, m, d, z) = z + m \cdot d.\mathrm{vec}$ and $\mathrm{mv}(\mathrm{false}, m, d, z) = z$. This re-centers parametric families around an offset base point during covering.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.mv_add` in `LangtonsAnt.CoverFamilies` (lines 229–234).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L229-L234

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.mv_add (f : Bool) (a n : Nat) (d : Drift) (z : Cell) :
    mv f (a + n) d z = mv f n d (mv f a d z) := by sorry
