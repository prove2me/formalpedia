-- Prove2me | solution 3 for ThreeSum.WeightedEnumeration.digitCost_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:31.594007+00:00
-- url     : https://prove2.me/submissions/92bb5705-fbe2-4a7f-8bbf-3c14b7a80f3d

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Definitions.hex_22.hex_14.Def_Submission_Weighted_Enumeration
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedEnumeration
theorem solution : digitCost 2 = 1025 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold digitCost; first | rfl | ring | abel | norm_num | simp_all | grind)
