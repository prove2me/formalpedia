-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_linear_D5_0002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:47.376059+00:00
-- url     : https://prove2.me/submissions/a6e45366-9a05-4f4a-96b2-7813ec4ae3db

import Definitions.hex_89.hex_de.Def_RealPinwheel_FiveSixths_LinearTreeD5_0002
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0002 linearTreeD5_0002 = true := by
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
  | (try unfold linearCoverCheck; try unfold codeFunctionD5; try unfold linearContextD5_0002; first | rfl | ring | abel | norm_num | simp_all | grind)
