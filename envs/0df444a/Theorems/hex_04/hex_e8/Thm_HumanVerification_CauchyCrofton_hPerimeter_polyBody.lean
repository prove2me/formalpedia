-- Prove2me | Theorems.hex_04.hex_e8.Thm_HumanVerification_CauchyCrofton_hPerimeter_polyBody
-- name    : HumanVerification.CauchyCrofton.hPerimeter_polyBody
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:55:10.449574+00:00
-- url     : https://prove2.me/theorems/04e8fa9d-7bae-5281-b253-dc4c9183f848
-- title:
--   Cauchy Crofton: h Perimeter poly Body
-- statement:
--   **Hausdorff perimeter of the inscribed polygon.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean#L56-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean#L56-L69

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.hPerimeter_polyBody (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    hPerimeter (polyBody K A h0) = ENNReal.ofReal (edgeLengthSum K A) := by sorry
