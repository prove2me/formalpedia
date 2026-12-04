-- Prove2me | solution 2 for GlobalTheory.LvT.BuiltChain.branching_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:59.435602+00:00
-- url     : https://prove2.me/submissions/e3f2f951-9435-47c0-a757-7ca12d41b2bd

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
namespace GlobalTheory.LvT.BuiltChain
theorem _root_.solution : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6 := Formalism.L2.DIV.BrJ.branching_interlacing_pairs
end GlobalTheory.LvT.BuiltChain
