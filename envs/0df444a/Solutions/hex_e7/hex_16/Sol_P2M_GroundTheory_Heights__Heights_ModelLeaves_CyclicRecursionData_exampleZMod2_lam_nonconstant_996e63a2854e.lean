-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ModelLeaves_CyclicRecursionData_exampleZMod2_lam_nonconstant_996e63a2854e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:32.973788+00:00
-- url     : https://prove2.me/submissions/27e22e6e-2b7f-4964-8086-e31c3e44cce9

import Mathlib
import Definitions.hex_88.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_IterateExamples_Statements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ModelLeaves
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.ModelLeaves
namespace CyclicRecursionData
theorem _root_.solution :
    CyclicRecursionData.exampleZMod2.lam 0 ≠ CyclicRecursionData.exampleZMod2.lam 1 := by
  simp [CyclicRecursionData.exampleZMod2, show (1 : ZMod 2) ≠ 0 by decide]
end CyclicRecursionData
end GroundTheory.Heights₂.Heights.ModelLeaves
