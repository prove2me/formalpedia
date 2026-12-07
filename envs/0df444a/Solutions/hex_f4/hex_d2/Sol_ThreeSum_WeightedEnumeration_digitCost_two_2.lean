-- Prove2me | solution 2 for ThreeSum.WeightedEnumeration.digitCost_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:59.343411+00:00
-- url     : https://prove2.me/submissions/a750fa9d-6ed8-4356-812a-cb6e4830c96f

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Definitions.hex_22.hex_14.Def_Submission_Weighted_Enumeration
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedEnumeration
theorem solution : digitCost 2 = 1025 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
