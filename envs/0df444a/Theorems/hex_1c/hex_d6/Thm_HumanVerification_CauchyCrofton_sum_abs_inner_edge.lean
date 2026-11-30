-- Prove2me | Theorems.hex_1c.hex_d6.Thm_HumanVerification_CauchyCrofton_sum_abs_inner_edge
-- name    : HumanVerification.CauchyCrofton.sum_abs_inner_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:49.529225+00:00
-- url     : https://prove2.me/theorems/1cd617b3-0827-5ff7-85d0-255ec7843acd
-- title:
--   Cauchy Crofton: sum abs inner edge
-- statement:
--   **Projection-variation identity.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L285-L308
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L285-L308

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.sum_abs_inner_edge (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {u : Point2} (hu : u ≠ 0) :
    ∑ j ∈ Finset.range A.m,
        |(inner ℝ (vtx K A ((j : ℤ) + 1) - vtx K A (j : ℤ)) u : ℝ)|
      = 2 * NRR.Geometry.ConvexBody.widthFunction (polyBody K A h0) u := by sorry
