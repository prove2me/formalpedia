-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:09:55.609929+00:00
-- url     : https://prove2.me/submissions/96b802c4-e53d-442c-95ec-9f1e160bf60b

import Definitions.hex_6a.hex_b4.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_all
import Theorems.hex_fa.hex_14.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w0
import Theorems.hex_f7.hex_30.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w1
import Theorems.hex_60.hex_24.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w2
import Theorems.hex_e7.hex_96.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w3
import Theorems.hex_ff.hex_a9.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w4
import Theorems.hex_37.hex_03.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w5
import Theorems.hex_ef.hex_56.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w6
import Theorems.hex_ab.hex_72.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w7
import Theorems.hex_b2.hex_a9.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w8
import Theorems.hex_f4.hex_33.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w9
import Theorems.hex_d9.hex_7a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w10
import Theorems.hex_11.hex_e1.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w11
import Theorems.hex_7e.hex_4d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I12_w12

open PinwheelDensity.ExactRange.Cover in
theorem solution : btOK certM4F9I12All = true := by
  have h : ∀ l r : BT, btOK (nd l r) = (btOK l && btOK r) := fun _ _ => rfl
  simp only [certM4F9I12All, h, certOK_m4F9I12_w0, certOK_m4F9I12_w1, certOK_m4F9I12_w2, certOK_m4F9I12_w3, certOK_m4F9I12_w4, certOK_m4F9I12_w5, certOK_m4F9I12_w6, certOK_m4F9I12_w7, certOK_m4F9I12_w8, certOK_m4F9I12_w9, certOK_m4F9I12_w10, certOK_m4F9I12_w11, certOK_m4F9I12_w12, Bool.and_self]
