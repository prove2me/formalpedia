-- Prove2me | Theorems.hex_05.hex_60.Thm_NRR_EMP_VariableBody_WeightBox_valContinuous_apply
-- name    : NRR.EMP.VariableBody.WeightBox.valContinuous_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:32:29.494274+00:00
-- url     : https://prove2.me/theorems/05603cad-0faa-462c-ab79-2f07546271a7
-- title:
--   Weight Box: val Continuous apply
-- statement:
--   The Weight Box construction uses the val Continuous apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean#L56-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean#L56-L57

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}

theorem NRR.EMP.VariableBody.WeightBox.valContinuous_apply (w : WeightBox n M) :
    valContinuous n M w = (w : Fin n → ℝ) := by sorry

attribute [defeq] NRR.EMP.VariableBody.WeightBox.valContinuous_apply
