-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_CntFormula_R6_ddS_ne_zero__7703bc3bdd87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:12.98823+00:00
-- url     : https://prove2.me/submissions/73862850-97a4-42fb-ae65-5b82e27bb35a

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_20.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (D : Formalism.BasicNotions.D7) : ddS D ≠ 0 := by
  unfold ddS
  rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  exact Ideal.map_ne_bot_of_ne_bot (differentIdeal_ne_bot)
end PI.UnitaryGroupMassFormula.CntFormula.R6
