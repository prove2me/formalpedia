-- Prove2me | Theorems.hex_05.hex_de.Thm_HumanVerification_CauchyCrofton_upcrossing_unique
-- name    : HumanVerification.CauchyCrofton.upcrossing_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:46.690481+00:00
-- url     : https://prove2.me/theorems/05decb0b-b015-529d-8572-7295e9def444
-- title:
--   Cauchy Crofton: upcrossing unique
-- statement:
--   **At most one up-crossing per period.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L245-L282
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L245-L282

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.upcrossing_unique (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {u : Point2} {t : ℝ} (ht : t ≠ 0) {j k : ℤ}
    (hj : (inner ℝ (vtx K A j) u : ℝ) ≤ t) (hj' : t < (inner ℝ (vtx K A (j + 1)) u : ℝ))
    (hk : (inner ℝ (vtx K A k) u : ℝ) ≤ t) (hk' : t < (inner ℝ (vtx K A (k + 1)) u : ℝ)) :
    ∃ q : ℤ, k = j + q * A.m := by sorry
