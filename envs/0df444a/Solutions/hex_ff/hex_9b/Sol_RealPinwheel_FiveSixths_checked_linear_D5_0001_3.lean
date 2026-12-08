-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_linear_D5_0001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:47.181223+00:00
-- url     : https://prove2.me/submissions/fcaa280c-4146-4a5e-933c-940dcebd61f2

import Definitions.hex_ce.hex_ff.Def_RealPinwheel_FiveSixths_LinearTreeD5_0001
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0001 linearTreeD5_0001 = true := by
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
  | (try unfold linearCoverCheck; try unfold codeFunctionD5; try unfold linearContextD5_0001; first | rfl | ring | abel | norm_num | simp_all | grind)
