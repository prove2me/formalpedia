-- Prove2me | Theorems.hex_00.hex_07.Thm_LangtonsAnt_single3_sound
-- name    : LangtonsAnt.single3_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:55.534703+00:00
-- url     : https://prove2.me/theorems/0007984f-c144-5541-b7e9-723efbd1d206
-- title:
--   Soundness of two-tier single-state search with $512 \times 512$ window
-- statement:
--   Let $\mathrm{fuel} \in \mathbb{N}$ and $\mathrm{cells} : \mathrm{List}\;\mathrm{Cell}$. If $\mathrm{single3}\;\mathrm{fuel}\;\mathrm{cells} = \mathrm{true}$ (succeeding either via the $512 \times 512$ windowed search $\mathrm{wsingle}$ or the hash-set fallback $\mathrm{singleF}$), then $\mathrm{Good}\;\mathrm{cells}$ holds.
--
--   This certifies the single-state leaf verifier used in the $512 \times 512$ three-black-cell box checkers `B0` and `B0W`.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 911–916).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L911-L916

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.single3_sound {fuel : Nat} {cells : List Cell} (h : single3 fuel cells = true) : Good cells := by sorry
