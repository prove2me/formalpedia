-- Prove2me | Theorems.hex_42.hex_31.Thm_LangtonsAnt_crossing_backward
-- name    : LangtonsAnt.crossing_backward
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.413934+00:00
-- url     : https://prove2.me/theorems/42314d7e-f941-525f-a2c2-b9140e669edf
-- title:
--   Backward crossing theorem for $n$ inserted periods
-- statement:
--   Let $L : \mathrm{Leveling}$ and $P \in \mathbb{N}$ with $P > 0$. For every $n \in \mathbb{N}$, $\sigma : \mathrm{State}$, and seams $s, s' \in \mathbb{Z}$ satisfying $\mathrm{CrossBackward}(L, P, \sigma, s, s')$, executing $P n$ steps transfers all $n$ stretched periods from the front seam $s$ to the wake seam $s'$:
--
--   $$\mathrm{run}(P \cdot n, \mathrm{stretchN}(L, s, n, \sigma)) = \mathrm{stretchN}(L, s', n, \sigma).$$
--
--   This is Lemma 3.4(b), justifying the backward-crossing rule of single- and multi-corridor insertion theorems.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 650–669).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L650-L669

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.crossing_backward {L : Leveling} {P : Nat} (hP : 0 < P) :
    ∀ (n : Nat) (σ : State) (s s' : Int), CrossBackward L P σ s s' →
      run (P * n) (stretchN L s n σ) = stretchN L s' n σ := by sorry
