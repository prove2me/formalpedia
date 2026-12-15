-- Prove2me | Theorems.hex_05.hex_0c.Thm_LangtonsAnt_leaf_sound_of
-- name    : LangtonsAnt.leaf_sound_of
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:58.467658+00:00
-- url     : https://prove2.me/theorems/050c28b7-260d-5473-94b5-d232b2d0fc21
-- title:
--   Leaf-level highway soundness parameterized by any sound line verifier
-- statement:
--   Let $\mathrm{ok} : \mathrm{Line} \to \mathrm{Bool}$ satisfy $\mathrm{LineSound}\;\mathrm{ok}$, and let $k \in \mathbb{N}$, $B : \mathrm{Box}$, $l : \mathrm{Line}$, and $us : \mathrm{List}\;\mathrm{Use}$. If $\mathrm{leafFits}\;k\;B\;l\;us = \mathrm{true}$ and $\mathrm{ok}\;l = \mathrm{true}$, then every member of $B$ reaches the highway:
--
--   $$\forall \nu : \mathbb{N} \to \mathbb{N},\quad \mathrm{Good}\;(\mathrm{boxAt}\;B\;\nu).$$
--
--   This decouples box-leaf soundness from the specific line checker implementation, enabling `Line.ok`, `Line.okQ`, and accepted-line hash sets to be substituted freely.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastLines` (lines 194–204).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastLines.lean#L194-L204

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
open LangtonsAnt

theorem LangtonsAnt.leaf_sound_of {ok : Line → Bool} (hok : LineSound ok) {k : Nat} {B : Box} {l : Line} {us : List Use}
    (h : leafFits k B l us = true) (hl : ok l = true) (ν : Nat → Nat) : Good (boxAt B ν) := by sorry
