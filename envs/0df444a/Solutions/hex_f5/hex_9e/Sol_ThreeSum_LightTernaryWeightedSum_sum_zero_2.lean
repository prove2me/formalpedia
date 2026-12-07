-- Prove2me | solution 2 for ThreeSum.LightTernaryWeightedSum.sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:41.545612+00:00
-- url     : https://prove2.me/submissions/890b0c88-9b59-4609-abbd-49d3558b5828

import Definitions.hex_f2.hex_69.Def_Submission_ThreeSum_LightLookupSum
import Definitions.hex_1d.hex_24.Def_Submission_ThreeSum_LightTernaryWeightedSum
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryWeightedSum
open Light Finset
theorem solution (weights keys : ℕ → ℕ) (f : ℕ → ℤ) : sum weights keys f 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
