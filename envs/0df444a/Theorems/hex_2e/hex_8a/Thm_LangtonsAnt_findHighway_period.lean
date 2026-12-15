-- Prove2me | Theorems.hex_2e.hex_8a.Thm_LangtonsAnt_findHighway_period
-- name    : LangtonsAnt.findHighway_period
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:37.169551+00:00
-- url     : https://prove2.me/theorems/2e8ad3ef-fac2-5910-89ef-d888a6b7d428
-- title:
--   Explicit highway onset from a successful highway certificate search
-- statement:
--   Let $\mathrm{cells} : \mathrm{List}\;\mathrm{Cell}$, $\mathrm{fuel}, F \in \mathbb{N}$, and $w : \mathrm{Drift}$. If `findHighway fuel 0 (initC cells) none = some (F, w)`, then the run of `ofCells cells` is periodic with period $P$ and drift $w.\mathrm{vec}$ starting at step $P \cdot F$:
--
--   $$\forall j \in \mathbb{N}, \quad (\mathrm{run}_{P F + j + P}(\mathrm{ofCells}(\mathrm{cells}))).\mathrm{pos} = (\mathrm{run}_{P F + j}(\mathrm{ofCells}(\mathrm{cells}))).\mathrm{pos} + w.\mathrm{vec}.$$
--
--   This gives an explicit periodicity onset time used to decompose all later ant visits into finitely many one-parameter highway families.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.findHighway_period` in `LangtonsAnt.CoverFamilies` (lines 110–120).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L110-L120

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.findHighway_period {cells : List Cell} {fuel F : Nat} {w : Drift}
    (h : findHighway fuel 0 (initC cells) none = some (F, w)) :
    ∀ j, (run (P * F + j + P) (ofCells cells)).pos = (run (P * F + j) (ofCells cells)).pos + w.vec := by sorry
