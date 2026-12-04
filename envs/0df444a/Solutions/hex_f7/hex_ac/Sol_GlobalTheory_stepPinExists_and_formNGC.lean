-- Prove2me | solution 1 for GlobalTheory.stepPinExists_and_formNGC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:09:40.425311+00:00
-- url     : https://prove2.me/submissions/df5c3036-58b1-49c5-add7-3b67db26fd66

import Mathlib
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Definitions.hex_ff.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormRelHolds
import Definitions.hex_52.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepPinExistsAndFormNGC
import Theorems.hex_54.hex_d3.Thm_Formalism_L2_SG_NGPin_stepPinExists
import Theorems.hex_0c.hex_75.Thm_Formalism_L2_SG_Pf_formNGC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    Formalism.L2.SG.NGAnalytic.StepPinExists ∧ Formalism.L2.SG.NGVanish.FormNGC :=
  ⟨Formalism.L2.SG.NGPin.stepPinExists, Formalism.L2.SG.Pf.formNGC_holds⟩
end GlobalTheory
