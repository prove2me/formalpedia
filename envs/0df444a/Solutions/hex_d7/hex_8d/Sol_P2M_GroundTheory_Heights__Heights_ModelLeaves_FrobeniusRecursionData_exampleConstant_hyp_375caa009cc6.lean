-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ModelLeaves_FrobeniusRecursionData_exampleConstant_hyp_375caa009cc6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:33.71905+00:00
-- url     : https://prove2.me/submissions/b6da096c-94d8-42c2-b4fa-436ed2c331ff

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
namespace FrobeniusRecursionData
theorem _root_.solution :
    ∀ σ, FrobeniusRecursionData.exampleConstant.lam σ = 2 := fun _ => rfl
end FrobeniusRecursionData
end GroundTheory.Heights₂.Heights.ModelLeaves
