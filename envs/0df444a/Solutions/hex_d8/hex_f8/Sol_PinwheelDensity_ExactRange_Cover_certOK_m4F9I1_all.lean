-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:11:33.135268+00:00
-- url     : https://prove2.me/submissions/b14dffae-c5db-4714-b2d0-6bb4d34fea3a

import Definitions.hex_d3.hex_35.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_all
import Theorems.hex_0b.hex_b4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I1_w0
import Theorems.hex_59.hex_68.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I1_w1
import Theorems.hex_e4.hex_12.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I1_w2
import Theorems.hex_74.hex_54.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I1_w3
import Theorems.hex_30.hex_10.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I1_w4

open PinwheelDensity.ExactRange.Cover in
theorem solution : btOK certM4F9I1All = true := by
  have h : ∀ l r : BT, btOK (nd l r) = (btOK l && btOK r) := fun _ _ => rfl
  simp only [certM4F9I1All, h, certOK_m4F9I1_w0, certOK_m4F9I1_w1, certOK_m4F9I1_w2, certOK_m4F9I1_w3, certOK_m4F9I1_w4, Bool.and_self]
