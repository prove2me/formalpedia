-- Prove2me | solution 1 for PI.FRS.coefSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:43:41.776165+00:00
-- url     : https://prove2.me/submissions/ceb3a1a8-2536-4851-8fb6-a0d0e96f065d

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
import Theorems.hex_0f.hex_4b.Thm_P2M_PI_FRS_coefX_smul__d67ce04137a7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
namespace PI.FRS
theorem _root_.solution : CoefSmul := by
  intro E _ _ _ S r T F a x k hx
  exact coefX_smul' F a x k hx
end PI.FRS
