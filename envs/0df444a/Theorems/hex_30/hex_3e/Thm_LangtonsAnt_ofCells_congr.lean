-- Prove2me | Theorems.hex_30.hex_3e.Thm_LangtonsAnt_ofCells_congr
-- name    : LangtonsAnt.ofCells_congr
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:10.06861+00:00
-- url     : https://prove2.me/theorems/303eb8da-8a6c-52e2-a73c-b516fbdfc9f8
-- title:
--   Extensionality of initial black-cell states under list equivalence
-- statement:
--   Let $l, l' : \mathrm{List}\; \mathrm{Cell}$ be two finite lists of cells having the same elements, i.e., $\forall z \in \mathbb{Z}^2,\; z \in l \iff z \in l'$. Then the corresponding initial states (ant at the origin facing north, with black cells given by membership in the list) are equal:
--
--   $$\bigl(\forall z \in \mathbb{Z}^2,\; z \in l \iff z \in l'\bigr) \implies \mathrm{ofCells}\; l = \mathrm{ofCells}\; l'.$$
--
--   This allows reordering or deduplicating black-cell lists—such as reversing contact chains or matching box members—without altering the dynamical state.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.ofCells_congr` in module `LangtonsAnt.Chains` (lines 38–45).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Chains.lean#L38-L45

import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains
open LangtonsAnt

theorem LangtonsAnt.ofCells_congr {l l' : List Cell} (h : ∀ z, z ∈ l ↔ z ∈ l') : ofCells l = ofCells l' := by sorry
