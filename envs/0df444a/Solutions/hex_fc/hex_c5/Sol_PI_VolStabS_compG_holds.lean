-- Prove2me | solution 1 for PI.VolStabS.compG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:54:00.378032+00:00
-- url     : https://prove2.me/submissions/50a7c447-2221-472e-aa9b-7e0211a35160

import Mathlib
import Definitions.hex_93.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PullLocSt
import Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
import Definitions.hex_d4.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_EventuallyStruct
import Theorems.hex_8c.hex_52.Thm_PI_VolStabS_CompGAux_compG_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution : CompG := by
  intro F E _ _ _ _ _ σ _hCM M J _hJ _ha _hc a _ha1 _ha2 _X0 _hT _hdet g
  exact CompGAux.compG_gen σ J a g
end PI.VolStabS
