-- Prove2me | solution 2 for ThreeSum.LightSupportMark.bit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:39.982705+00:00
-- url     : https://prove2.me/submissions/1e750553-e19c-4db4-9f04-c97bf983fed6

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Mathlib.Data.Finset.Range
import Definitions.hex_9d.hex_ff.Def_Submission_ThreeSum_LightSupportMark
set_option autoImplicit false
open ThreeSum ThreeSum.LightSupportMark
open Light Finset
theorem solution (key valid : ℕ → ℕ) (r : ℕ) : bit key valid r 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
