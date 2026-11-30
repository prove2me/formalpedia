-- Prove2me | Theorems.hex_24.hex_c1.Thm_HumanVerification_CauchyCrofton_integral_abs_cos_full_period
-- name    : HumanVerification.CauchyCrofton.integral_abs_cos_full_period
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:36.331327+00:00
-- url     : https://prove2.me/theorems/24c148ae-f889-5411-9f16-536a8ed42eb4
-- title:
--   Cauchy Crofton: integral abs cos full period
-- statement:
--   Full-period integral of the absolute cosine.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L28-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L28-L87

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.integral_abs_cos_full_period (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - φ)|) = 4 := by sorry
