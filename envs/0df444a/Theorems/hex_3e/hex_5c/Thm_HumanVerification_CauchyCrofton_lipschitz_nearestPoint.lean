-- Prove2me | Theorems.hex_3e.hex_5c.Thm_HumanVerification_CauchyCrofton_lipschitz_nearestPoint
-- name    : HumanVerification.CauchyCrofton.lipschitz_nearestPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:05:31.704475+00:00
-- url     : https://prove2.me/theorems/3e5ccfef-d1fa-5825-9fc4-8ad0cd240a31
-- title:
--   Cauchy Crofton: lipschitz nearest Point
-- statement:
--   The nearest-point projection is globally one-Lipschitz.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/NearestProjection.lean#L71-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/NearestProjection.lean#L71-L75

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.lipschitz_nearestPoint (K : Body) :
    LipschitzWith 1 (nearestPoint K) := by sorry
