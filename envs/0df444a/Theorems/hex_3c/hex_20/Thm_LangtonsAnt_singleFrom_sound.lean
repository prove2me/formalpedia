-- Prove2me | Theorems.hex_3c.hex_20.Thm_LangtonsAnt_singleFrom_sound
-- name    : LangtonsAnt.singleFrom_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.049473+00:00
-- url     : https://prove2.me/theorems/3c209ab7-9ce4-5bd9-b60b-f5a985a4896f
-- title:
--   Depth-$0$ soundness of single-state sparse highway search
-- statement:
--   The depth-$0$ state verifier `fun _ c _ => singleFrom c` satisfies $\mathrm{StateSound}\;0$:
--
--   $$\mathrm{StateSound}\;0\;(\mathrm{fun}\;\_\;c\;\_ \Rightarrow \mathrm{singleFrom}\;c),$$
--
--   meaning that whenever $\mathrm{singleFrom}\;c = \mathrm{true}$ for a computable state $c$ equal in abstraction to $\mathrm{run}\;t\;(\mathrm{ofCells}\;\zeta)$ (with any valid visited-cell set `seen`), $\mathrm{Closed}\;0\;\zeta\;(t + 1)$ (i.e., $\mathrm{Good}\;\zeta$) holds.
--
--   This serves as the depth-$0$ base case for recursive state closure in the three-black-cell covering hierarchy.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.CloseState` (lines 34–44).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CloseState.lean#L34-L44

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
open LangtonsAnt

theorem LangtonsAnt.singleFrom_sound : StateSound 0 (fun _ c _ => singleFrom c) := by sorry
