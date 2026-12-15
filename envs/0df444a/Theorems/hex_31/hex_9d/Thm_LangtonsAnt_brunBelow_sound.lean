-- Prove2me | Theorems.hex_31.hex_9d.Thm_LangtonsAnt_brunBelow_sound
-- name    : LangtonsAnt.brunBelow_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:37.858835+00:00
-- url     : https://prove2.me/theorems/319d4dee-439a-592a-a691-293290b7d7ee
-- title:
--   Soundness of half-plane-constrained bitmask runs
-- statement:
--   For any $n \in \mathbb{N}$ and $b, b' : \mathrm{BState}$, suppose $\mathrm{brunBelow}(n, b) = \mathrm{some}\; b'$ (requiring both $\mathrm{Interior}$ and $\mathrm{key} < 5120$ before each of the $n$ steps) and $\mathrm{Clean}(b.\mathrm{grid})$. Then the abstracted run agrees with $b'.\mathrm{abs}$, cleanliness is preserved, and the ant remains in the diagonal half-plane $x + y \le -25$ throughout the first $n$ positions:
--
--   $$\bigl(\mathrm{run}(n, b.\mathrm{abs}) = b'.\mathrm{abs} \;\land\; \mathrm{Clean}(b'.\mathrm{grid})\bigr) \;\land\; \forall j < n,\; (\mathrm{run}(j, b.\mathrm{abs})).\mathrm{pos}.x + (\mathrm{run}(j, b.\mathrm{abs})).\mathrm{pos}.y \le -25.$$
--
--   This certifies path confinement (hypothesis H1 of the Highway Lemma) during the verification period of the blank-grid highway.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Bitmask` (lines 180–202).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Bitmask.lean#L180-L202

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
open LangtonsAnt

theorem LangtonsAnt.brunBelow_sound : ∀ (n : Nat) (b b' : BState), brunBelow n b = some b' → Clean b.grid →
    (run n b.abs = b'.abs ∧ Clean b'.grid) ∧
    ∀ j, j < n → (run j b.abs).pos.x + (run j b.abs).pos.y ≤ -25 := by sorry
