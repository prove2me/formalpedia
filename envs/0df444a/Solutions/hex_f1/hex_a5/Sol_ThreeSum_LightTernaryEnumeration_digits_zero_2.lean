-- Prove2me | solution 2 for ThreeSum.LightTernaryEnumeration.digits_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:16.606053+00:00
-- url     : https://prove2.me/submissions/884d2805-0dba-49a7-b4c8-f18b89ba89c0

import Definitions.hex_21.hex_d0.Def_Submission_ThreeSum_LightSubsetEnumeration
import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_08.hex_4f.Def_Submission_ThreeSum_LightTernaryEnumeration
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryEnumeration
open Light ThreeSum.TernaryEnumeration ThreeSum.TernaryAddresses
open ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
theorem solution : digits 0 = [0] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold digits; first | rfl | simp_all | ring | omega | grind | aesop)
