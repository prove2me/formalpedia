-- Prove2me | Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
-- name    : LangtonsAnt.mem_posList
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:20.486995+00:00
-- url     : https://prove2.me/theorems/00b6f02b-f0a0-5bd7-adc5-c6347af60cc0
-- title:
--   Membership of every visited cell in the abstract position list
-- statement:
--   For every $n \in \mathbb{N}$, state $\sigma$, and index $j < n$, the ant's position at step $j$ belongs to `posList n σ`:
--
--   $$j < n \implies (\mathrm{run}_j(\sigma)).\mathrm{pos} \in \mathrm{posList}_n(\sigma).$$
--
--   This converts list-based `List.all` checks over a block's positions into universal bounds over every time step $j < n$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.mem_posList` in `LangtonsAnt.Checker` (lines 126–132).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L126-L132

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.mem_posList : ∀ (n : Nat) (σ : State) (j : Nat), j < n → (run j σ).pos ∈ posList n σ := by sorry
