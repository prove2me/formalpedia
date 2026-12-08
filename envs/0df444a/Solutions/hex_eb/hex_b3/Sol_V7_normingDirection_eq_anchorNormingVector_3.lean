-- Prove2me | solution 3 for V7.normingDirection_eq_anchorNormingVector
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:38.5604+00:00
-- url     : https://prove2.me/submissions/a72b7566-70c2-4aaa-a188-6aae7c9d01ee

import Definitions.hex_85.hex_6b.Def_V7_ControllerStatements
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
set_option autoImplicit true
open V7
theorem solution (q : ℝ) (g : Point d) :
    normingDirection q g = O3.anchorNormingVector q g := by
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
  | (try unfold normingDirection; try unfold O3.anchorNormingVector; first | rfl | ring | abel | norm_num | simp_all | grind)
