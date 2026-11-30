-- Prove2me | Theorems.hex_22.hex_2f.Thm_NRR_EMP_addConstWeight_apply
-- name    : NRR.EMP.addConstWeight_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:11:34.271541+00:00
-- url     : https://prove2.me/theorems/222f0188-3b06-517d-872e-b2036821119c
-- title:
--   EMP: add Const Weight apply
-- statement:
--   The EMP construction uses the add Const Weight apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L43-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L43-L44

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.addConstWeight_apply (w : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    addConstWeight w c i = w i + c := by sorry

attribute [defeq] NRR.EMP.addConstWeight_apply
