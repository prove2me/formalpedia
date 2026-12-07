-- Prove2me | solution 2 for NRR.EMP.VariableBody.WeightBox.ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:49:01.958321+00:00
-- url     : https://prove2.me/submissions/e4e9bea1-de72-485f-82fb-eec98d3313fc

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}
theorem solution {u v : WeightBox n M}
    (h : (u : Fin n → ℝ) = (v : Fin n → ℝ)) :
    u = v := by 
  first | (apply Subtype.ext; assumption) | (ext; simp_all) | (ext _; simp_all) | (ext _ _; simp_all) | (apply Subtype.ext; ext; simp_all)
