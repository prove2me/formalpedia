-- Prove2me | solution 3 for ThreeSum.LightSupportMark.bit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:26.277028+00:00
-- url     : https://prove2.me/submissions/756789ac-b482-4d40-b887-bf3fc072f1ff

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Mathlib.Data.Finset.Range
import Definitions.hex_9d.hex_ff.Def_Submission_ThreeSum_LightSupportMark
set_option autoImplicit false
open ThreeSum ThreeSum.LightSupportMark
open Light Finset
theorem solution (key valid : ℕ → ℕ) (r : ℕ) : bit key valid r 0 = 0 := by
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
  | (try unfold bit; try unfold key; try unfold valid; first | rfl | simp_all | ring | omega | grind | aesop)
