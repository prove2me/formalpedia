-- Prove2me | Theorems.hex_2b.hex_5f.Thm_LangtonsAnt_crossing_backward_pos
-- name    : LangtonsAnt.crossing_backward_pos
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.562952+00:00
-- url     : https://prove2.me/theorems/2b5f1440-3a29-5aed-a00b-eb3f309de4a6
-- title:
--   Ant positions during the inserted periods of a backward crossing
-- statement:
--   Let $L : \mathrm{Leveling}$ and $P \in \mathbb{N}$ with $P > 0$. For every $n \in \mathbb{N}$, $\sigma : \mathrm{State}$, and seams $s, s' \in \mathbb{Z}$ satisfying $\mathrm{CrossBackward}(L, P, \sigma, s, s')$, and for every period index $j < n$ and intra-period offset $i \le P$, the ant's position at step $P j + i$ is the base block position at step $i$ shifted by $(n - j) \cdot L.u$:
--
--   $$(\mathrm{run}(P \cdot j + i, \mathrm{stretchN}(L, s, n, \sigma))).\mathrm{pos} = (\mathrm{run}(i, \sigma)).\mathrm{pos} + (n - j) \cdot L.u.$$
--
--   This second part of Lemma 3.4(b) tracks every visited cell across a backward crossing for visit-set bounds and multi-stretch clearance.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 671–709).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L671-L709

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.crossing_backward_pos {L : Leveling} {P : Nat} (hP : 0 < P) :
    ∀ (n : Nat) (σ : State) (s s' : Int), CrossBackward L P σ s s' →
      ∀ j i, j < n → i ≤ P →
        (run (P * j + i) (stretchN L s n σ)).pos = (run i σ).pos + Cell.nsmul (n - j) L.u := by sorry
