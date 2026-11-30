-- Prove2me | Theorems.hex_32.hex_fa.Thm_HumanVerification_CauchyCrofton_cross_smul_right
-- name    : HumanVerification.CauchyCrofton.cross_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:38:25.486686+00:00
-- url     : https://prove2.me/theorems/32fa67f1-fb9e-54a9-96eb-87e405c35a34
-- title:
--   Cauchy Crofton: cross smul right
-- statement:
--   The Cauchy Crofton construction uses the cross smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L41-L42
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L41-L42

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.cross_smul_right (a : ℝ) (x y : Point2) : cross x (a • y) = a * cross x y := by sorry
