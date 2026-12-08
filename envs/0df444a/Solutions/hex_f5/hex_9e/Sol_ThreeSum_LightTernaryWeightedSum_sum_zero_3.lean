-- Prove2me | solution 3 for ThreeSum.LightTernaryWeightedSum.sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:29.124092+00:00
-- url     : https://prove2.me/submissions/0d226ce4-0366-4fbc-a668-b3726ebe75c0

import Definitions.hex_f2.hex_69.Def_Submission_ThreeSum_LightLookupSum
import Definitions.hex_1d.hex_24.Def_Submission_ThreeSum_LightTernaryWeightedSum
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryWeightedSum
open Light Finset
theorem solution (weights keys : ℕ → ℕ) (f : ℕ → ℤ) : sum weights keys f 0 = 0 := by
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
  | (try unfold sum; try unfold weights; try unfold keys; first | rfl | simp_all | ring | omega | grind | aesop)
