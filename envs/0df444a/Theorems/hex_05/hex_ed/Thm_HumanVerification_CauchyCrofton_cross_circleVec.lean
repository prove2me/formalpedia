-- Prove2me | Theorems.hex_05.hex_ed.Thm_HumanVerification_CauchyCrofton_cross_circleVec
-- name    : HumanVerification.CauchyCrofton.cross_circleVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:40:13.606151+00:00
-- url     : https://prove2.me/theorems/05ed1c66-4e56-55a6-bfbb-a53b2ca7285a
-- title:
--   Cauchy Crofton: cross circle Vec
-- statement:
--   The Cauchy Crofton construction uses the cross circle Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L52-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L52-L54

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.cross_circleVec (α β : ℝ) : cross (circleVec α) (circleVec β) = Real.sin (β - α) := by sorry
