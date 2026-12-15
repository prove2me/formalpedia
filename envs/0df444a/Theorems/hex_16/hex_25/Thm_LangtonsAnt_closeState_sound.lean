-- Prove2me | Theorems.hex_16.hex_25.Thm_LangtonsAnt_closeState_sound
-- name    : LangtonsAnt.closeState_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.220056+00:00
-- url     : https://prove2.me/theorems/1625fcc2-81da-57a4-b977-f85768ef02a7
-- title:
--   Soundness of hash-set single-state closure combinator
-- statement:
--   Let $r \in \mathbb{N}$, let $f : \mathrm{List}\;\mathrm{Cell} \to \mathrm{CSt} \to \mathrm{Std.HashSet}\;\mathrm{Cell} \to \mathrm{Bool}$ satisfy $\mathrm{StateSound}\;r\;f$, and let $g : \mathrm{Box} \to \mathrm{Bool}$ satisfy $\mathrm{BoxSound}\;r\;g$. Then $\mathrm{closeState}\;f\;g$ satisfies
--
--   $$\mathrm{StateSound}\;(r + 1)\;(\mathrm{closeState}\;f\;g).$$
--
--   This specializes parameterized state closure to the hash-set near-contact walker `walkNear f`, used when child states require further recursive closure.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.CloseState` (lines 266–268).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CloseState.lean#L266-L268

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
open LangtonsAnt

theorem LangtonsAnt.closeState_sound {r : Nat} {f : List Cell → CSt → Std.HashSet Cell → Bool} {g : Box → Bool}
    (hf : StateSound r f) (hg : BoxSound r g) : StateSound (r + 1) (closeState f g) := by sorry
