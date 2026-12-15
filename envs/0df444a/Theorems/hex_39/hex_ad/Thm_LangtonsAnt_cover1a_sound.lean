-- Prove2me | Theorems.hex_39.hex_ad.Thm_LangtonsAnt_cover1a_sound
-- name    : LangtonsAnt.cover1a_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:37.225192+00:00
-- url     : https://prove2.me/theorems/39adc424-878f-5f37-8bee-456578f6d582
-- title:
--   Soundness of one-parameter family covering along the first coordinate
-- statement:
--   Let $F : \mathrm{Fam}$ be a two-black-cell parametric family, let $l_a, b \in \mathbb{N}$, and let $\mathrm{toks}, \mathrm{rest} : \mathrm{List}\;\mathbb{Z}$ be untrusted token streams. If `cover1a F la b toks = some rest`, then every member `(a, b)` with $l_a \le a$ reaches a highway:
--
--   $$\forall a \in \mathbb{N},\; l_a \le a \implies \mathrm{Good}(F.\mathrm{at}\; a\; b).$$
--
--   This certifies an infinite one-parameter slice of a family by settling finitely many initial points with `single` and the infinite tail with one `check1` guard.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.cover1a_sound` in `LangtonsAnt.CoverFamilies` (lines 432–478).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L432-L478

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.cover1a_sound {F : Fam} {la b : Nat} {toks rest : List Int}
    (h : cover1a F la b toks = some rest) : ∀ a, la ≤ a → Good (F.at a b) := by sorry
