-- Prove2me | solution 2 for ThreeSum.LightTernaryEnumeration.output_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:31.928147+00:00
-- url     : https://prove2.me/submissions/af7f162b-3a28-4378-b915-9116c4562b77

import Definitions.hex_21.hex_d0.Def_Submission_ThreeSum_LightSubsetEnumeration
import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_08.hex_4f.Def_Submission_ThreeSum_LightTernaryEnumeration
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero


set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryEnumeration
open Light ThreeSum.TernaryEnumeration ThreeSum.TernaryAddresses
open ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
theorem solution (T pref : ℕ) : output 0 T pref = [pref] := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
