-- Prove2me | Theorems.hex_45.hex_9e.Thm_HumanVerification_CauchyCrofton_rad_periodic
-- name    : HumanVerification.CauchyCrofton.rad_periodic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:14.142355+00:00
-- url     : https://prove2.me/theorems/459e48fe-25a0-53db-945d-d6e3b055b390
-- title:
--   Cauchy Crofton: rad periodic
-- statement:
--   `2π`-periodicity of the radial function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L292-L295
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L292-L295

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.rad_periodic (θ : ℝ) : rad K (θ + 2 * Real.pi) = rad K θ := by sorry
