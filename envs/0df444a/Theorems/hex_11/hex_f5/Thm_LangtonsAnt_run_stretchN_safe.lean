-- Prove2me | Theorems.hex_11.hex_f5.Thm_LangtonsAnt_run_stretchN_safe
-- name    : LangtonsAnt.run_stretchN_safe
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.326507+00:00
-- url     : https://prove2.me/theorems/11f539a7-868c-5648-b2ba-e17f6d04eab2
-- title:
--   Commutation of seam-safe runs with $n$-period stretching
-- statement:
--   Let $L : \mathrm{Leveling}$, $s \in \mathbb{Z}$, $k, n \in \mathbb{N}$, and $\sigma : \mathrm{State}$. Assume $\mathrm{Safe}(L, s, k, \sigma)$, meaning either the ant stays below the fill strip before step $k$ and below $s$ at step $k$ ($\bigl(\forall i < k,\; L.\mathrm{lev}((\mathrm{run}(i, \sigma)).\mathrm{pos}) < s - 4\bigr) \land L.\mathrm{lev}((\mathrm{run}(k, \sigma)).\mathrm{pos}) < s$), or the ant stays at or above $s$ throughout ($\forall i \le k,\; s \le L.\mathrm{lev}((\mathrm{run}(i, \sigma)).\mathrm{pos})$). Then:
--
--   $$\mathrm{run}(k, \mathrm{stretchN}(L, s, n, \sigma)) = \mathrm{stretchN}(L, s, n, \mathrm{run}(k, \sigma)).$$
--
--   This unifies the low- and high-side branches of Lemma 3.2 for concise use in double- and multi-stretch guards.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 878–882).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L878-L882

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.run_stretchN_safe {L : Leveling} {s : Int} {k : Nat} {σ : State} (h : Safe L s k σ) (n : Nat) :
    run k (stretchN L s n σ) = stretchN L s n (run k σ) := by sorry
