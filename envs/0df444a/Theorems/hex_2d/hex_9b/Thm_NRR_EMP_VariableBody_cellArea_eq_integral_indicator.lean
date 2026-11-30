-- Prove2me | Theorems.hex_2d.hex_9b.Thm_NRR_EMP_VariableBody_cellArea_eq_integral_indicator
-- name    : NRR.EMP.VariableBody.cellArea_eq_integral_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:03.692123+00:00
-- url     : https://prove2.me/theorems/2d9be0f7-f5e8-5b14-a464-b8a0883e7fec
-- title:
--   Variable Body: cell Area eq integral indicator
-- statement:
--   **Cell area as an indicator integral.** The restricted cell area equals the Lebesgue integral
--   of the `0/1` indicator of the cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L44-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L44-L51

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.cellArea_eq_integral_indicator
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    cellArea hA C s w i =
      ∫ x, (cellSet hA C s w i).indicator (fun _ => (1 : ℝ)) x ∂volume := by sorry
