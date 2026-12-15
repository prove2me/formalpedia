-- Prove2me | Theorems.hex_08.hex_8e.Thm_LangtonsAnt_stretchN_pos
-- name    : LangtonsAnt.stretchN_pos
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:51.026972+00:00
-- url     : https://prove2.me/theorems/088ede8f-be17-57b9-a0f4-a79dbce52858
-- title:
--   Closed-form ant position under $n$-period stretching
-- statement:
--   For any leveling $L : \mathrm{Leveling}$, seam $s \in \mathbb{Z}$, stretch count $n \in \mathbb{N}$, and state $\sigma : \mathrm{State}$, the ant's position after $n$ stretches is fixed if it lies below $s$ and shifted by $n \cdot L.u$ otherwise:
--
--   $$(\mathrm{stretchN}(L, s, n, \sigma)).\mathrm{pos} = \begin{cases} \sigma.\mathrm{pos} & \text{if } L.\mathrm{lev}(\sigma.\mathrm{pos}) < s, \\ \sigma.\mathrm{pos} + n \cdot L.u & \text{otherwise.} \end{cases}$$
--
--   This packages the low- and high-side position lemmas into one closed expression matching `moveCell`.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1062–1067).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1062-L1067

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.stretchN_pos (L : Leveling) (s : Int) (n : Nat) (σ : State) :
    (stretchN L s n σ).pos = if L.lev σ.pos < s then σ.pos else σ.pos + Cell.nsmul n L.u := by sorry
