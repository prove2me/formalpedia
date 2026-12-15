-- Prove2me | Theorems.hex_35.hex_93.Thm_LangtonsAnt_moveBy_eq
-- name    : LangtonsAnt.moveBy_eq
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:09.339526+00:00
-- url     : https://prove2.me/theorems/3593da47-b4b8-596f-85e2-4468afaa00a9
-- title:
--   Factorization of `moveBy` through active stretches `movedOf`
-- statement:
--   For every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$, stretch list $cs : \mathrm{List}\; \mathrm{Spec}$, and cell $z \in \mathbb{Z}^2$:
--
--   $$\mathrm{moveBy}\; \nu\; cs\; z = \mathrm{shiftBy}\; \nu\; (\mathrm{movedOf}\; cs\; z)\; z,$$
--
--   where `movedOf cs z` collects the `(id, d)` pairs of those stretches $a \in cs$ satisfying $a.s \le a.d.\mathrm{lev}(z)$ and `shiftBy ν` sums $\nu(i) \cdot d.\mathrm{vec}$ over the collected pairs.
--
--   This decouples the parameter-independent selection of active stretches `movedOf cs z` from the parameter-dependent linear shift `shiftBy ν`, enabling compact visit-list entries.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.moveBy_eq` in module `LangtonsAnt.ListsMany` (lines 182–192).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ListsMany.lean#L182-L192

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
open LangtonsAnt

theorem LangtonsAnt.moveBy_eq (ν : Nat → Nat) : ∀ (cs : List Spec) (z : Cell), moveBy ν cs z = shiftBy ν (movedOf cs z) z := by sorry
