-- Prove2me | Theorems.hex_34.hex_24.Thm_HumanVerification_CauchyCrofton_hausdorffMeasure_edge
-- name    : HumanVerification.CauchyCrofton.hausdorffMeasure_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:34.044734+00:00
-- url     : https://prove2.me/theorems/3424244f-8126-5051-9f47-39ad709a9135
-- title:
--   Cauchy Crofton: hausdorff Measure edge
-- statement:
--   One-dimensional Hausdorff measure of an edge.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean#L29-L31
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean#L29-L31

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.hausdorffMeasure_edge (j : ℤ) :
    (μH[1] : Measure Point2) (edge K A j) = edist (vtx K A j) (vtx K A (j + 1)) := by sorry
