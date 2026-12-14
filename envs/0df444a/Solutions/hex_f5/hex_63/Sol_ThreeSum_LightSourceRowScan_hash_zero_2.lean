-- Prove2me | solution 2 for ThreeSum.LightSourceRowScan.hash_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:02.800999+00:00
-- url     : https://prove2.me/submissions/41b848f5-aca8-4531-8ec1-a0eacf77e74d

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_2c.hex_8b.Def_Submission_ThreeSum_LightMaskBits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_12.hex_f5.Def_Submission_ThreeSum_LightSourceRowScan
set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceRowScan
open Light Finset
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem solution (bits w0 w1 : ℕ → ℕ) : hash bits w0 w1 0=0 := by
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
  | (try unfold bits; first | rfl | simp_all | ring | omega | grind | aesop)
