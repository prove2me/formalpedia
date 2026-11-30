-- Prove2me | solution 1 for MassDataLevelSSteps.frameStd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:16.518428+00:00
-- url     : https://prove2.me/submissions/137f29dd-1d6c-4d4c-b8f2-4d1d552ca82b

import Mathlib
import Definitions.hex_78.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobLevelSOf
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Theorems.hex_4f.hex_ec.Thm_MassDataLevelSSteps_FrameW_frameOf_isStd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
namespace MassDataLevelSSteps
theorem _root_.solution : FrameStd := by
  intro D X w
  exact ⟨_, FrameW.frameOf_isStd X w⟩
end MassDataLevelSSteps
