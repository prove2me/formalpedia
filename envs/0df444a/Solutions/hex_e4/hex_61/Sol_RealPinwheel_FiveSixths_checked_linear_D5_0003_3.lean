-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_linear_D5_0003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:47.461167+00:00
-- url     : https://prove2.me/submissions/bc71fd5d-82e0-4299-925b-65d4e31de475

import Definitions.hex_04.hex_ff.Def_RealPinwheel_FiveSixths_LinearTreeD5_0003
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0003 linearTreeD5_0003 = true := by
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
  | (try unfold linearCoverCheck; try unfold codeFunctionD5; try unfold linearContextD5_0003; first | rfl | ring | abel | norm_num | simp_all | grind)
