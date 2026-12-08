-- Prove2me | solution 3 for ThreeSum.SourceBuckets.offset_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:21.131592+00:00
-- url     : https://prove2.me/submissions/0d378ebc-c596-4aa4-8aa6-cd41c1e0b5b7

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
  | (try unfold offset; try unfold key; first | rfl | simp_all | ring | omega | grind | aesop)
