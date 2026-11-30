-- Prove2me | solution 1 for PI.WSF.schurFock_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:38:49.230836+00:00
-- url     : https://prove2.me/submissions/208647ab-d4e2-4510-8ff5-46e35a6f550d

import Definitions.hex_8a.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_Assembly
import Definitions.hex_55.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_ConstructionA
import Definitions.hex_fa.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_ConstructionB
import Definitions.hex_62.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_ConstructionC
import Definitions.hex_4a.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_SchurFockOf
import Theorems.hex_d5.hex_d0.Thm_PI_WSF_evaluation_at_one
import Theorems.hex_8a.hex_62.Thm_PI_WSF_schurFock_of_steps
import Theorems.hex_3c.hex_73.Thm_PI_WSF_schurOrth_of
import Theorems.hex_02.hex_9e.Thm_PI_WSF_unitary_haar_measure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WSF
namespace PI.WSF
theorem _root_.solution (h : PI.HwIrred) : PI.SchurFock :=
  schurFock_of_steps unitary_haar_measure (schurOrth_of h evaluation_at_one)
end PI.WSF
