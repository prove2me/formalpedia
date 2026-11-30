-- Prove2me | Theorems.hex_22.hex_bb.Thm_NRR_PowerDiagram_cell_convex
-- name    : NRR.PowerDiagram.cell_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:35:44.612354+00:00
-- url     : https://prove2.me/theorems/22bb44f4-6064-576c-8144-e9bdbde260b8
-- title:
--   Power Diagram: cell convex
-- statement:
--   Every power cell is convex: it is an intersection of convex half‑spaces.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellGeometry.lean#L26-L29
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellGeometry.lean#L26-L29

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.cell_convex (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) :
    Convex ℝ (cell s w i) := by sorry
