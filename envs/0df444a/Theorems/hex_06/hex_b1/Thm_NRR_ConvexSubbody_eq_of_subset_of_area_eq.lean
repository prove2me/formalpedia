-- Prove2me | Theorems.hex_06.hex_b1.Thm_NRR_ConvexSubbody_eq_of_subset_of_area_eq
-- name    : NRR.ConvexSubbody.eq_of_subset_of_area_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:24.777051+00:00
-- url     : https://prove2.me/theorems/06b11b8c-152d-50e2-b3fa-dd7aa4f2e8e2
-- title:
--   Convex Subbody: eq of subset of area eq
-- statement:
--   **Area rigidity for nested convex subbodies.** If the carrier of `C` is contained in that of
--   `D`, both have equal area, and `D` has positive area, then `C = D`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaRigidity.lean#L77-L91
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaRigidity.lean#L77-L91

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open MeasureTheory Metric
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.eq_of_subset_of_area_eq
    {C D : ConvexSubbody K}
    (hCD : (C.body : Set Plane) ⊆ (D.body : Set Plane))
    (harea : C.area = D.area)
    (hDpos : 0 < D.area) :
    C = D := by sorry
