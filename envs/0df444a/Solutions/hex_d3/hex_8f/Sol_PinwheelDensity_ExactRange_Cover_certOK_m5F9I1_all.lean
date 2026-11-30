-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5F9I1_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:32:20.031712+00:00
-- url     : https://prove2.me/submissions/a7d006fd-9189-453e-8c5b-2b5bf6629b81

import Definitions.hex_cc.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_all
import Theorems.hex_ca.hex_8c.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5F9I1_w0
import Theorems.hex_bb.hex_c3.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5F9I1_w1
import Theorems.hex_60.hex_04.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5F9I1_w2
import Theorems.hex_d6.hex_4e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5F9I1_w3

open PinwheelDensity.ExactRange.Cover in
theorem solution : btOK certM5F9I1All = true := by
  have h : ∀ l r : BT, btOK (nd l r) = (btOK l && btOK r) := fun _ _ => rfl
  simp only [certM5F9I1All, h, certOK_m5F9I1_w0, certOK_m5F9I1_w1, certOK_m5F9I1_w2, certOK_m5F9I1_w3, Bool.and_self]
