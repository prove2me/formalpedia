-- Prove2me | Theorems.hex_29.hex_e2.Thm_LangtonsAnt_crun_fst
-- name    : LangtonsAnt.crun_fst
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:19.994197+00:00
-- url     : https://prove2.me/theorems/29e2dab8-7179-5ac0-bab7-937915b08317
-- title:
--   Final-state soundness of the position-logging executable simulator
-- statement:
--   For every step count $n \in \mathbb{N}$ and every computable state $c : \mathrm{CSt}$, the final computable state `(crun n c).1` returned by the position-logging simulator abstracts to `run n c.abs`:
--
--   $$(\mathrm{crun}_n(c)).1.\mathrm{abs} = \mathrm{run}_n(c.\mathrm{abs}).$$
--
--   This verifies the end-of-block state component used when constructing computable `Block` records.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.crun_fst` in `LangtonsAnt.Checker` (lines 107–111).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L107-L111

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.crun_fst : ∀ (n : Nat) (c : CSt), (crun n c).1.abs = run n c.abs := by sorry
