-- Prove2me | solution 1 for ThreeSum.TernaryQuery.coordinateZeta_coordinateInverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:06:12.572943+00:00
-- url     : https://prove2.me/submissions/3d3918ca-1c07-4243-b7cf-1b5cbc45b7c5

import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_2e.hex_d5.Def_Submission_ThreeSum_TernaryQuery
import Theorems.hex_59.hex_54.Thm_ThreeSum_TernaryQuery_zetaDigit_inverseDigit
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords



set_option autoImplicit false
open ThreeSum ThreeSum.TernaryQuery
open ThreeSum.TernaryJointType
open ThreeSum.TernaryBank
namespace ThreeSum.TernaryQuery
theorem _root_.solution {N : ℕ} (i : Fin N)
    (f : TritWord N → ℤ) : coordinateZeta i (coordinateInverse i f) = f := by
  funext R
  unfold coordinateZeta coordinateInverse
  simp only [Function.update_self, Function.update_idem]
  rw [zetaDigit_inverseDigit]
  simp
end ThreeSum.TernaryQuery
