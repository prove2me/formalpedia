-- Prove2me | solution 1 for NRR.EMP.VariableBody.WeightBox.ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:21.503303+00:00
-- url     : https://prove2.me/submissions/90313f51-5a05-4d69-af5c-787de7c92787

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Theorems.hex_05.hex_60.Thm_NRR_EMP_VariableBody_WeightBox_valContinuous_apply
attribute [local simp] NRR.EMP.VariableBody.WeightBox.valContinuous_apply

set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}
namespace NRR.EMP.VariableBody.WeightBox
theorem _root_.solution {u v : WeightBox n M}
    (h : (u : Fin n → ℝ) = (v : Fin n → ℝ)) :
    u = v :=
  Subtype.ext h
end NRR.EMP.VariableBody.WeightBox
