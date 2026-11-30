-- Prove2me | solution 1 for eq_iff_locallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T16:11:56.460049+00:00
-- url     : https://prove2.me/submissions/1b203cca-b144-49c1-90ba-7c693335d798

import Definitions.hex_2f.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeEquality_AvoidP
import Definitions.hex_e5.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeEquality_EpNontrivial
import Definitions.hex_5d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeEquality_CoreFgOfLe
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Theorems.hex_50.hex_b8.Thm_PI_LocLatEq_W_avoidP
import Theorems.hex_6e.hex_44.Thm_PI_LocLatEq_W_coreP_of_unitP_avoidP_intP
import Theorems.hex_21.hex_43.Thm_PI_LocLatEq_W_intP
import Theorems.hex_9f.hex_03.Thm_PI_LocLatEq_W_locLatEq_of
import Theorems.hex_7d.hex_de.Thm_PI_LocLatEq_W_unitP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LocLatEq.Stmt :=
  PI.LocLatEq.W.locLatEq_of PI.LocLatEq.W.unitP PI.LocLatEq.W.avoidP
    (PI.LocLatEq.W.coreP_of_unitP_avoidP_intP PI.LocLatEq.W.unitP PI.LocLatEq.W.avoidP PI.LocLatEq.W.intP)
