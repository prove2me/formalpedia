-- Prove2me | Theorems.hex_0b.hex_c2.Thm_LangtonsAnt_parCell_at
-- name    : LangtonsAnt.parCell_at
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:39.450382+00:00
-- url     : https://prove2.me/theorems/0bc26daf-9af2-534e-916d-064628258131
-- title:
--   Preservation of parent box cells under child-box reparameterization
-- statement:
--   Let $ns \in \mathbb{N}$ and let $e : \mathrm{Entry}$ satisfy $e.\mathrm{idsOk}\;ns = \mathrm{true}$. For every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$, every index $j \in \mathbb{N}$ satisfying $e.\mathrm{range.ok}\;\nu\;j$, and every parent box cell $c : \mathrm{BCell}$ with $c.2.\mathrm{length} = ns$,
--
--   $$\mathrm{bcellAt}\;(\mathrm{kidNu}\;ns\;e\;\nu\;j)\;(\mathrm{parCell}\;e.\mathrm{split}\;c) = \mathrm{bcellAt}\;\nu\;c.$$
--
--   This ensures that every existing black cell of a parent state evaluates to the same position under the reparameterized coordinates of a child box.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.KidsParam` (lines 323–353).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/KidsParam.lean#L323-L353

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
open LangtonsAnt

theorem LangtonsAnt.parCell_at {ns : Nat} {e : Entry} (h : e.idsOk ns = true) (ν : Nat → Nat) (j : Nat)
    (hj : e.range.ok ν j) (c : BCell) (hc : c.2.length = ns) :
    bcellAt (kidNu ns e ν j) (parCell e.split c) = bcellAt ν c := by sorry
