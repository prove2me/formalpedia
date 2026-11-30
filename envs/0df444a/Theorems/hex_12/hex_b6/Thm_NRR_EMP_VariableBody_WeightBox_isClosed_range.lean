-- Prove2me | Theorems.hex_12.hex_b6.Thm_NRR_EMP_VariableBody_WeightBox_isClosed_range
-- name    : NRR.EMP.VariableBody.WeightBox.isClosed_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:50.785629+00:00
-- url     : https://prove2.me/theorems/12b6261f-25ef-4cf3-a212-9e1adc4f30b2
-- title:
--   Weight Box: is Closed range
-- statement:
--   The range of the coordinate projection is closed (it is a finite product of closed intervals).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean#L67-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean#L67-L70

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}

theorem NRR.EMP.VariableBody.WeightBox.isClosed_range :
    IsClosed (Set.range fun w : WeightBox n M => (w : Fin n → ℝ)) := by sorry
