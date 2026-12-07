-- Prove2me | solution 2 for V7.normingDirection_eq_anchorNormingVector
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:44.660477+00:00
-- url     : https://prove2.me/submissions/14c80f4b-a887-46d3-89be-0ba962e0a03b

import Definitions.hex_85.hex_6b.Def_V7_ControllerStatements
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
set_option autoImplicit true
open V7
theorem solution (q : ℝ) (g : Point d) :
    normingDirection q g = O3.anchorNormingVector q g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
