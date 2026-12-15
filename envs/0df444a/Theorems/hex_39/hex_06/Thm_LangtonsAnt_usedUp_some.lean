-- Prove2me | Theorems.hex_39.hex_06.Thm_LangtonsAnt_usedUp_some
-- name    : LangtonsAnt.usedUp_some
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:40.514238+00:00
-- url     : https://prove2.me/theorems/3906a576-1436-5248-b5cd-276d3cfb7a09
-- title:
--   Extraction of exact token consumption from the stream-exhaustion check
-- statement:
--   For every $o : \mathrm{Option}\;(\mathrm{List}\;\mathbb{Z})$, if `usedUp o = true`, then $o = \mathrm{some}\; []$.
--
--   This bridges the boolean check `usedUp` to a concrete successful parse with no leftover guard tokens.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.usedUp_some` in `LangtonsAnt.CoverFamilies` (lines 390–396).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L390-L396

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.usedUp_some {o : Option (List Int)} (h : usedUp o = true) : o = some [] := by sorry
