-- Prove2me | solution 1 for PI.Tr.transferenceMinima_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T05:17:51.49269+00:00
-- url     : https://prove2.me/submissions/73759179-0eeb-4b54-84b1-c5a7517ada0e

import Mathlib
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_b2.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_TransferenceKey
import Definitions.hex_63.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_DualTransport
import Definitions.hex_9b.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Minima
import Definitions.hex_da.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Skeleton
import Theorems.hex_fa.hex_19.Thm_PI_Tr_key_of_steps
import Theorems.hex_a5.hex_53.Thm_PI_minima_of_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open PI PI.Tr
namespace PI.Tr
theorem _root_.solution (hP : PoissonBasis) (hB : DualTransport) (hG : GaussStep)
    (hS : KeySmall) : PI.TransferenceMinima :=
  PI.minima_of_key (key_of_steps hP hB hG hS)
end PI.Tr
