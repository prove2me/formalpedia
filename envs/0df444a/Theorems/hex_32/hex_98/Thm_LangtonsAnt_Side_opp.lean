-- Prove2me | Theorems.hex_32.hex_98.Thm_LangtonsAnt_Side_opp
-- name    : LangtonsAnt.Side.opp
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:19.837733+00:00
-- url     : https://prove2.me/theorems/3298d556-23d9-5c2f-b03b-0ba79ccc0e77
-- title:
--   Outer-layer side condition for an opposite-direction crossing
-- statement:
--   Let $LB$ and $L$ be opposite levelings (`Opp LB L`), let $b \in \mathbb{Z}$ be a seam, $P \in \mathbb{N}$, and $\tau$ a state. If every position of the $P$-step block from $\tau$ stays strictly below $b - 4$ in $LB$-level, i.e.,
--
--   $$\forall i \le P, \quad LB.\mathrm{lev}((\mathrm{run}_i(\tau)).\mathrm{pos}) < b - 4,$$
--
--   then `Side LB b L.u P τ` holds. This provides the outer-layer clearance condition when an inner crossing moves along the drift opposite to an outer corridor.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.Side.opp` in `LangtonsAnt.StretchMany` (lines 984–992).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L984-L992

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.Side.opp {LB L : Leveling} (h : Opp LB L) {b : Int} {P : Nat} {τ : State}
    (hc : ∀ i, i ≤ P → LB.lev (run i τ).pos < b - 4) : Side LB b L.u P τ := by sorry
