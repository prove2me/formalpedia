-- Prove2me | solution 2 for ThreeSum.SourceBuckets.offset_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:37.473933+00:00
-- url     : https://prove2.me/submissions/0b041f67-24f4-4ffc-81b1-f18cf5361573

import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Definitions.hex_b5.hex_14.Def_Submission_ThreeSum_SourceBuckets
set_option autoImplicit false
open ThreeSum ThreeSum.SourceBuckets
open Finset LightHistogram
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
theorem solution (key : ℕ → ℕ) (N : ℕ) : offset key N 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
