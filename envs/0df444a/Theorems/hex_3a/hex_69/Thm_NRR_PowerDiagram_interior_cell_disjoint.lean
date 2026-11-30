-- Prove2me | Theorems.hex_3a.hex_69.Thm_NRR_PowerDiagram_interior_cell_disjoint
-- name    : NRR.PowerDiagram.interior_cell_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:46.716184+00:00
-- url     : https://prove2.me/theorems/3a693f73-9505-5e62-9952-830ddaa3a7bc
-- title:
--   Power Diagram: interior cell disjoint
-- statement:
--   Distinct nondegenerate power cells have disjoint interiors: their intersection is an open
--   set contained in a null hyperplane, hence empty.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellOverlap.lean#L54-L66
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellOverlap.lean#L54-L66

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
set_option autoImplicit true
open NRR MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.interior_cell_disjoint (s : Fin n → E2) (w : Fin n → ℝ) {i j : Fin n}
    (hij : sepNormal s i j ≠ 0) :
    Disjoint (interior (cell s w i)) (interior (cell s w j)) := by sorry
