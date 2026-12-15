-- Prove2me | Theorems.hex_35.hex_bd.Thm_LangtonsAnt_check2_sound
-- name    : LangtonsAnt.check2_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:36.531721+00:00
-- url     : https://prove2.me/theorems/35bd007c-711f-56fe-a336-acd3e59e5fcc
-- title:
--   Soundness of the executable two-stretch family highway checker
-- statement:
--   Let $d_1, d_2, w : \mathrm{Drift}$, $\mathrm{lo}_1, \mathrm{lo}_2 \in \mathbb{Z}$, $\mathrm{cells} : \mathrm{List}\;\mathrm{Cell}$, $\mathrm{final} \in \mathbb{N}$, and $\mathrm{evs} : \mathrm{List}\;(\mathbb{N} \times \mathrm{Ev})$. If `check2 d1 lo1 d2 lo2 cells w final evs = true`, then for every pair of stretching multiplicities $n_1, n_2 \in \mathbb{N}$, the corresponding member of the two-stretch family with initial seams $\mathrm{lo}_1 + 4$ and $\mathrm{lo}_2 + 4$ reaches the period-$P$ highway with drift $w$:
--
--   $$\forall n_1, n_2 \in \mathbb{N}, \quad \mathrm{ReachesHighway}\; w\; (\mathrm{member2}\; d_1\; (\mathrm{lo}_1 + 4)\; d_2\; (\mathrm{lo}_2 + 4)\; \mathrm{cells}\; n_1\; n_2).$$
--
--   This is the main soundness theorem for two-corridor families (both parallel and perpendicular), settling an infinite two-parameter family from a single finite verification.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.check2_sound` in `LangtonsAnt.Checker` (lines 1188–1248).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L1188-L1248

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.check2_sound {d1 : Drift} {lo1 : Int} {d2 : Drift} {lo2 : Int} {cells : List Cell} {w : Drift}
    {final : Nat} {evs : List (Nat × Ev)} (h : check2 d1 lo1 d2 lo2 cells w final evs = true) (n1 n2 : Nat) :
    ReachesHighway w (member2 d1 (lo1 + 4) d2 (lo2 + 4) cells n1 n2) := by sorry
