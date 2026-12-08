-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_linear_D5_0000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:47.513564+00:00
-- url     : https://prove2.me/submissions/f865c1c9-7133-45fc-a822-0174f3025906

import Definitions.hex_49.hex_95.Def_RealPinwheel_FiveSixths_LinearTreeD5_0000
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0000 linearTreeD5_0000 = true := by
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
  | (try unfold linearCoverCheck; try unfold codeFunctionD5; try unfold linearContextD5_0000; first | rfl | ring | abel | norm_num | simp_all | grind)
