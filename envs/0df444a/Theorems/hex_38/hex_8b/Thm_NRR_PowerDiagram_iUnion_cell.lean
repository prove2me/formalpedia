-- Prove2me | Theorems.hex_38.hex_8b.Thm_NRR_PowerDiagram_iUnion_cell
-- name    : NRR.PowerDiagram.iUnion_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:35:51.467406+00:00
-- url     : https://prove2.me/theorems/388b5af9-a00d-52aa-a6b2-d89f2eae0bb9
-- title:
--   Power Diagram: i Union cell
-- statement:
--   The power cells cover the whole plane. Requires at least one site (`[NeZero n]`): for each
--   `x`, pick an index `i` minimizing the finite family `j ↦ powerDist s w j x`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellGeometry.lean#L39-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellGeometry.lean#L39-L47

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

theorem NRR.PowerDiagram.iUnion_cell [NeZero n] (s : Fin n → E2) (w : Fin n → ℝ) :
    ⋃ i, cell s w i = Set.univ := by sorry
