-- Prove2me | Theorems.hex_10.hex_75.Thm_LangtonsAnt_stretchN_pos_low
-- name    : LangtonsAnt.stretchN_pos_low
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.635066+00:00
-- url     : https://prove2.me/theorems/10754051-c2fb-5cb1-a2f4-21f4e6e33f7d
-- title:
--   Position invariance below the seam under $n$-period stretching
-- statement:
--   Let $L : \mathrm{Leveling}$ and $s \in \mathbb{Z}$. For every $n \in \mathbb{N}$ and state $\sigma : \mathrm{State}$ whose ant stands strictly below the seam ($L.\mathrm{lev}(\sigma.\mathrm{pos}) < s$), $n$-fold stretching leaves the ant's position unchanged:
--
--   $$(\mathrm{stretchN}(L, s, n, \sigma)).\mathrm{pos} = \sigma.\mathrm{pos}.$$
--
--   This provides the low-side branch of the closed-form ant position formula for stretched states.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 329–335).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L329-L335

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.stretchN_pos_low (L : Leveling) (s : Int) :
    ∀ (n : Nat) (σ : State), L.lev σ.pos < s → (stretchN L s n σ).pos = σ.pos := by sorry
