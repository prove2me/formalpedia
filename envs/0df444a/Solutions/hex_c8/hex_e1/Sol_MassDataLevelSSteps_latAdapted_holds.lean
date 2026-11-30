-- Prove2me | solution 1 for MassDataLevelSSteps.latAdapted_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:22.661307+00:00
-- url     : https://prove2.me/submissions/67e6d402-89ac-43f4-a5aa-55c874011755

import Mathlib
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_2a.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatAdapted
import Theorems.hex_02.hex_8f.Thm_MassDataLevelSSteps_LatW_adapted
import Theorems.hex_a9.hex_eb.Thm_MassDataLevelSSteps_LatW_Kf_eq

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
theorem _root_.solution : LatAdapted := by
  intro D X w
  exact ⟨LatW.LX X, LatW.LW X, LatW.LY X, LatW.adapted X w, LatW.Kf_eq X⟩
end MassDataLevelSSteps
