-- Prove2me | Theorems.hex_0e.hex_f9.Thm_LangtonsAnt_sameB_at
-- name    : LangtonsAnt.sameB_at
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.442733+00:00
-- url     : https://prove2.me/theorems/0ef9e68e-cc3d-5926-890a-3bad27dd09e3
-- title:
--   Membership equivalence of evaluated boxes from syntactic box equality
-- statement:
--   Let $B, L : \mathrm{Box}$ satisfy `sameB B L = true` (every base-cell/vector pair in $B$ appears in $L$ and vice versa). Then for every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$ and every cell $z \in \mathbb{Z}^2$, the evaluated cell lists have identical membership:
--
--   $$\mathrm{sameB}\; B\; L = \mathrm{true} \implies \forall \nu : \mathbb{N} \to \mathbb{N},\; \forall z \in \mathbb{Z}^2,\; \bigl(z \in \mathrm{boxAt}\; B\; \nu \iff z \in \mathrm{boxAt}\; L\; \nu\bigr).$$
--
--   This lets box-leaf verification ignore differences in the ordering or multiplicity of cells between a box and a line's generated box.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.sameB_at` in module `LangtonsAnt.CoverBox` (lines 366–377).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L366-L377

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.sameB_at {B L : Box} (h : sameB B L = true) (ν : Nat → Nat) (z : Cell) :
    z ∈ boxAt B ν ↔ z ∈ boxAt L ν := by sorry
