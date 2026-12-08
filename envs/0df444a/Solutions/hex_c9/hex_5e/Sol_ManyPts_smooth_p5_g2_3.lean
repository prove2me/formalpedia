-- Prove2me | solution 3 for ManyPts.smooth_p5_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:33:53.652892+00:00
-- url     : https://prove2.me/submissions/6fab8147-3d69-44a2-9cdb-5d170c4636f3

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [1,0,4,0,0,0,1] [1,0,1,0,4] [0,0,0,4,0,1] 5 = true := by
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
