-- Prove2me | Theorems.hex_42.hex_91.Thm_LangtonsAnt_nearCore_sound
-- name    : LangtonsAnt.nearCore_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:52.61751+00:00
-- url     : https://prove2.me/theorems/4291c984-6dcc-5088-9947-07070f933915
-- title:
--   Soundness of the near first-cell two-black-cell verifier
-- statement:
--   Let $z_1 \in \mathbb{Z}^2$ be a first black cell, $t_1 \in \mathbb{N}$ a timestamp, and $\mathrm{toks} : \mathrm{List}\;\mathbb{Z}$ an untrusted guard-token list. If `nearCore z1 t1 toks = true`, then `ofCells [z1]` reaches a highway and every second black cell $z_2 \neq z_1$ visited by the `[z1]`-run at any time $t \ge t_1$ also yields a highway configuration:
--
--   $$\mathrm{Good}\;[z_1] \;\land\; \forall t \ge t_1,\; \forall z_2 \in \mathbb{Z}^2,\; (\mathrm{run}_t(\mathrm{ofCells}\;[z_1])).\mathrm{pos} = z_2 \implies z_2 \neq z_1 \implies \mathrm{Good}\;[z_1, z_2].$$
--
--   This directly discharges the `hfirst` obligation of `two_cells_reduction` for every near first-contact cell $z_1$ on the blank-grid trajectory.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.nearCore_sound` in `LangtonsAnt.CoverLists` (lines 62–129).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverLists.lean#L62-L129

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
open LangtonsAnt

theorem LangtonsAnt.nearCore_sound {z1 : Cell} {t1 : Nat} {toks : List Int} (h : nearCore z1 t1 toks = true) :
    Good [z1] ∧ ∀ t, t1 ≤ t → ∀ z2, (run t (ofCells [z1])).pos = z2 → z2 ≠ z1 → Good [z1, z2] := by sorry
