-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ModelLeaves_TrivialFlagRoots_exampleZMod4_x_ne_zero_421e2bf7ed8f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:34.256407+00:00
-- url     : https://prove2.me/submissions/4c850c86-2db7-47b9-836d-e990a58f866e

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
namespace TrivialFlagRoots
theorem _root_.solution : TrivialFlagRoots.exampleZMod4.x ≠ 0 := by
  intro h
  have := congrFun h 0
  revert this
  decide
end TrivialFlagRoots
end GroundTheory.Heights₂.Heights.ModelLeaves
