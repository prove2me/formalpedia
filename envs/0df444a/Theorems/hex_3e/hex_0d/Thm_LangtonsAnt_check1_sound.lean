-- Prove2me | Theorems.hex_3e.hex_0d.Thm_LangtonsAnt_check1_sound
-- name    : LangtonsAnt.check1_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:35.994963+00:00
-- url     : https://prove2.me/theorems/3e0dbcdc-ba61-5d3b-947e-57d15c7a8321
-- title:
--   Soundness of the executable single-stretch family highway checker
-- statement:
--   Let $d, w : \mathrm{Drift}$, $\mathrm{lo} \in \mathbb{Z}$, $\mathrm{cells} : \mathrm{List}\;\mathrm{Cell}$, $\mathrm{final} \in \mathbb{N}$, and $\mathrm{evs} : \mathrm{List}\;(\mathbb{N} \times \mathrm{Ev})$. If `check1 d lo cells w final evs = true`, then for every $n \in \mathbb{N}$, the $n$-th member of the single-stretch family with initial seam $\mathrm{lo} + 4$ reaches the period-$P$ highway with drift $w$:
--
--   $$\forall n \in \mathbb{N}, \quad \mathrm{ReachesHighway}\; w\; (\mathrm{member1}\; d\; (\mathrm{lo} + 4)\; \mathrm{cells}\; n).$$
--
--   This is the main soundness theorem for single-corridor families, certifying infinitely many black-cell configurations from one finite boolean check.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.check1_sound` in `LangtonsAnt.Checker` (lines 727–752).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L727-L752

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.check1_sound {d : Drift} {lo : Int} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × Ev)} (h : check1 d lo cells w final evs = true) (n : Nat) :
    ReachesHighway w (member1 d (lo + 4) cells n) := by sorry
