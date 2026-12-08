-- Prove2me | solution 3 for ManyPts.smooth_p11_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:33:53.615234+00:00
-- url     : https://prove2.me/submissions/8a9c3d13-344d-4480-bd7c-042c27b1ce6f

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [9,0,8,0,2,0,1] [5,0,8,0,3] [0,4,0,2,0,5] 11 = true := by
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
  | (try unfold bezoutOK; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
