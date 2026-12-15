-- Prove2me | Theorems.hex_11.hex_4c.Thm_LangtonsAnt_inserted_index
-- name    : LangtonsAnt.inserted_index
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:51.011404+00:00
-- url     : https://prove2.me/theorems/114ce52c-be59-5908-98b5-593c291d29d7
-- title:
--   Period-and-offset decomposition of an inserted crossing step
-- statement:
--   Let $P, n, k \in \mathbb{N}$ satisfy $P > 0$, $n > 0$, and $k \le P \cdot n$. Then there exist a period index $j \in \mathbb{N}$ and an intra-period step $i \in \mathbb{N}$ such that:
--
--   $$j < n \;\land\; i \le P \;\land\; k = P \cdot j + i.$$
--
--   This arithmetic decomposition indexes every step $k \le P n$ of an inserted crossing (including the endpoint $k = P n$) in the form required by `crossing_forward_pos` and `crossing_backward_pos`.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1183–1191).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1183-L1191

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.inserted_index {P n k : Nat} (hP : 0 < P) (hn : 0 < n) (hk : k ≤ P * n) :
    ∃ j i, j < n ∧ i ≤ P ∧ k = P * j + i := by sorry
