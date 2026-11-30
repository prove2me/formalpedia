-- Prove2me | solution 1 for PI.NGStepBBW.haar_measure_index_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:51:34.265869+00:00
-- url     : https://prove2.me/submissions/d980045e-e92c-4f56-9988-2054d81f21ee

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Theorems.hex_27.hex_78.Thm_PI_NGStepBBW_haarIdx_of_open
import Theorems.hex_a1.hex_99.Thm_PI_NGStepBBW_local_orbit_isOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
namespace PI.NGStepBBW
theorem _root_.solution : HaarIdx := haarIdx_of_open local_orbit_isOpen
end PI.NGStepBBW
