-- Prove2me | Theorems.hex_43.hex_0c.Thm_LangtonsAnt_farList_sound
-- name    : LangtonsAnt.farList_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:52.383664+00:00
-- url     : https://prove2.me/theorems/430cf8d2-4a55-5b86-abde-75a4b181eb0e
-- title:
--   Soundness of visited-cell enumeration for far one-cell families
-- statement:
--   Let $d, w$ be highway drifts, $\mathrm{lo} \in \mathbb{Z}$, $\mathrm{cells}$ a list of cells, $\mathrm{final}, t_{\min} \in \mathbb{N}$, $\mathrm{evs}$ an indexed event list, and $L$ a `FarList` structure (recording crossing count $L.m_0$, lists $L.\mathrm{lo}, L.\mathrm{hi}, L.\mathrm{cs}, L.\mathrm{qs}$, and side flag $L.f$). Assume that `farList d lo cells w final evs tmin = some L`. Then for every stretch parameter $n \in \mathbb{N}$ and every step $t \in \mathbb{N}$ satisfying $t_{\min} + P \cdot n \cdot L.m_0 \le t$ (with $P = 104$):
--
--   $$\mathrm{FarDen}\; d\; w\; n\; L\; \bigl(\mathrm{run}\; t\; (\mathrm{stretchN}\; d.\mathrm{lvl}\; (\mathrm{lo} + 4)\; n\; (\mathrm{ofCells}\; \mathrm{cells}))\bigr).\mathrm{pos},$$
--
--   meaning the ant's position at step $t$ lies in $\mathrm{DenV}\; d\; n\; L.\mathrm{lo}\; L.\mathrm{hi}\; L.\mathrm{cs}$ or equals $\mathrm{mv}(L.f, n, d, q) + m' \cdot w.\mathrm{vec}$ for some $q \in L.\mathrm{qs}$ and $m' \in \mathbb{N}$.
--
--   This formalizes the visit-list decomposition (Formula (4.1)) that describes every cell visited from time $t_{\min} + 104\,n\,L.m_0$ onward by every member of a one-cell far family at once.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.farList_sound` in module `LangtonsAnt.CoverLists` (lines 621–737).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverLists.lean#L621-L737

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
open LangtonsAnt

theorem LangtonsAnt.farList_sound {d : Drift} {lo : Int} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × Ev)} {tmin : Nat} {L : FarList}
    (h : farList d lo cells w final evs tmin = some L) (n : Nat) :
    ∀ t, tmin + P * n * L.m0 ≤ t →
      FarDen d w n L (run t (stretchN d.lvl (lo + 4) n (ofCells cells))).pos := by sorry
