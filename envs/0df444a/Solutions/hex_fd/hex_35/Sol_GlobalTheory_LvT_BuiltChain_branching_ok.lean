-- Prove2me | solution 1 for GlobalTheory.LvT.BuiltChain.branching_ok
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:51:06.720677+00:00
-- url     : https://prove2.me/submissions/5b3aa6dd-baf3-4524-9114-a3c915d80aa5

import Mathlib
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Definitions.hex_a5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BranchingOk
import Theorems.hex_c5.hex_97.Thm_Formalism_L2_DIV_BrJ_branching_interlacing_pairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.BuiltChain
theorem solution : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6 := by
  exact Formalism.L2.DIV.BrJ.branching_interlacing_pairs
