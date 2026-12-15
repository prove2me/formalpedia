-- Prove2me | Theorems.hex_23.hex_76.Thm_LangtonsAnt_seamChk_up
-- name    : LangtonsAnt.seamChk_up
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:20.870275+00:00
-- url     : https://prove2.me/theorems/2376847b-b086-535d-8fc9-97b891f53783
-- title:
--   Soundness of the seam-move checker for upward seam shifts
-- statement:
--   Let $d : \mathrm{Drift}$, $b : \mathrm{Block}$ satisfy `b.Ok τ`, and $s, s' \in \mathbb{Z}$ satisfy $s \le s'$. If `seamChk d b s s' = true`, then the coloring of $\tau$ is $d.\mathrm{lvl}.u$-periodic on $[s, s')$ and the ant of $\tau$ lies outside $[s, s')$:
--
--   $$\left(\forall z,\; s \le d.\mathrm{lvl}.\mathrm{lev}(z) < s' \implies \tau.\mathrm{col}(z) = \tau.\mathrm{col}(z - d.\mathrm{lvl}.u)\right) \;\land\; \left(d.\mathrm{lvl}.\mathrm{lev}(\tau.\mathrm{pos}) < s \lor s' \le d.\mathrm{lvl}.\mathrm{lev}(\tau.\mathrm{pos})\right).$$
--
--   This discharges the hypotheses of upward seam-repositioning rules (`seamUp`) across single-, two-, and timed-corridor checkers.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.seamChk_up` in `LangtonsAnt.Checker` (lines 305–314).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L305-L314

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.seamChk_up {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {s s' : Int} (hs : s ≤ s')
    (h : seamChk d b s s' = true) :
    (∀ z, s ≤ d.lvl.lev z → d.lvl.lev z < s' → τ.col z = τ.col (z - d.lvl.u)) ∧
    (d.lvl.lev τ.pos < s ∨ s' ≤ d.lvl.lev τ.pos) := by sorry
