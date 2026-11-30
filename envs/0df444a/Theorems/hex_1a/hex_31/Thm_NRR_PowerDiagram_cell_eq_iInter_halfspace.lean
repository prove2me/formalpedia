-- Prove2me | Theorems.hex_1a.hex_31.Thm_NRR_PowerDiagram_cell_eq_iInter_halfspace
-- name    : NRR.PowerDiagram.cell_eq_iInter_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:15:21.31805+00:00
-- url     : https://prove2.me/theorems/1a311133-ea1c-5ba5-a57d-30f87daf04bb
-- title:
--   Power Diagram: cell eq i Inter halfspace
-- statement:
--   Each power cell is the exact intersection over `j` of the closed half‑spaces
--   `Halfspace.of (sepNormal s i j) (sepOffset s w i j)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAlgebra.lean#L56-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAlgebra.lean#L56-L59

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.cell_eq_iInter_halfspace (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) :
    cell s w i = ⋂ j, NRR.Halfspace.of (sepNormal s i j) (sepOffset s w i j) := by sorry
