-- Prove2me | Theorems.hex_34.hex_b8.Thm_HumanVerification_CauchyCrofton_aedisjoint_edge
-- name    : HumanVerification.CauchyCrofton.aedisjoint_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:12:18.699143+00:00
-- url     : https://prove2.me/theorems/34b84bb2-ca17-49f2-9562-8edb43d74132
-- title:
--   Cauchy Crofton: aedisjoint edge
-- statement:
--   Distinct edges are almost everywhere disjoint.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean#L39-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean#L39-L53

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.aedisjoint_edge (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j k : Fin A.m} (hjk : j ≠ k) :
    AEDisjoint (μH[1] : Measure Point2) (edge K A (j : ℤ)) (edge K A (k : ℤ)) := by sorry
