-- Prove2me | Theorems.hex_31.hex_cd.Thm_LangtonsAnt_moveBy_lin
-- name    : LangtonsAnt.moveBy_lin
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.501796+00:00
-- url     : https://prove2.me/theorems/31cd6e01-891c-502f-a679-8077afb96e92
-- title:
--   Affine decomposition of line displacements in box coordinates
-- statement:
--   Let $k \in \mathbb{N}$ be the number of box parameters, $\mathrm{us} : \mathrm{List}\; \mathrm{Use}$ assign each stretch a parameter index $j$, offset $m$, and multiplier $q$ (so stretch $a$ is applied $\mathrm{useNu}\; \mathrm{us}\; \nu\; a = m + q \cdot \nu(j)$ times), and $\nu : \mathbb{N} \to \mathbb{N}$. For every stretch list $cs : \mathrm{List}\; \mathrm{Spec}$ satisfying `usesOk k us cs = true` (every stretch's assigned parameter index is strictly less than $k$) and every cell $z \in \mathbb{Z}^2$:
--
--   $$\mathrm{moveBy}\; (\mathrm{useNu}\; \mathrm{us}\; \nu)\; cs\; z = \mathrm{lbase}\; \mathrm{us}\; cs\; z + \mathrm{lin}\; \nu\; 0\; (\mathrm{lvec}\; k\; \mathrm{us}\; cs\; z).$$
--
--   This expresses the displacement of any cell under a stack of affine-parameterized stretches as a constant base cell plus a linear combination of $k$ box direction vectors.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.moveBy_lin` in module `LangtonsAnt.CoverBox` (lines 309–349).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L309-L349

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.moveBy_lin (k : Nat) (us : List Use) (ν : Nat → Nat) :
    ∀ (cs : List Spec), usesOk k us cs = true → ∀ z,
      moveBy (useNu us ν) cs z = lbase us cs z + lin ν 0 (lvec k us cs z) := by sorry
