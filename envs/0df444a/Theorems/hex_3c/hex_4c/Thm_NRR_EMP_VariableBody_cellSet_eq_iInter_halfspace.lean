-- Prove2me | Theorems.hex_3c.hex_4c.Thm_NRR_EMP_VariableBody_cellSet_eq_iInter_halfspace
-- name    : NRR.EMP.VariableBody.cellSet_eq_iInter_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:34:12.811794+00:00
-- url     : https://prove2.me/theorems/3c4c3a62-bdad-5c50-ae34-231294e1a5b8
-- title:
--   Variable Body: cell Set eq i Inter halfspace
-- statement:
--   **Full halfspace representation.** The restricted power cell of site `i` inside the variable
--   body `C` equals the parent body `C.body` intersected with the closed lower halfspaces over all
--   `j`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L79-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L79-L87

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)

theorem NRR.EMP.VariableBody.cellSet_eq_iInter_halfspace
    (C : BodySpace K A) (s : Config n)
    (w : Fin n → ℝ) (i : Fin n) :
    cellSet hA C s w i =
      (C.body : Set Plane) ∩
        ⋂ j, Geometry.lowerClosedHalfspace
          (sepNormal s i j) (sepOffset s w i j) := by sorry
