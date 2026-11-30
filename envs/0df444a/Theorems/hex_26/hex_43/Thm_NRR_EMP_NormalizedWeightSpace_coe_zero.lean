-- Prove2me | Theorems.hex_26.hex_43.Thm_NRR_EMP_NormalizedWeightSpace_coe_zero
-- name    : NRR.EMP.NormalizedWeightSpace.coe_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:18:07.39101+00:00
-- url     : https://prove2.me/theorems/2643c546-872d-5760-af00-58642378d707
-- title:
--   Normalized Weight Space: coe zero
-- statement:
--   The Normalized Weight Space construction uses the coe zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L41-L43
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L41-L43

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
open NRR.EMP.NormalizedWeightSpace

theorem NRR.EMP.NormalizedWeightSpace.coe_zero :
    ((zero n : EMP.NormalizedWeightSpace n) : Fin n → ℝ) = 0 := by sorry

attribute [defeq] NRR.EMP.NormalizedWeightSpace.coe_zero
