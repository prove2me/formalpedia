-- Prove2me | solution 1 for hasse_order_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:17.387987+00:00
-- url     : https://prove2.me/submissions/a4d860b2-c3b0-4197-8476-00b3b416e998

import Definitions.hex_f2.hex_85.Def_Formalism_PeriodIntegrals_HasseOrdBd
import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_4d.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_OrthogonalSplitPolarizationVanishes
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_AddPreservesExpCongruence
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Theorems.hex_41.hex_d0.Thm_PI_HasseOrdBdW_addPreservesExpCongruence
import Theorems.hex_b9.hex_f9.Thm_PI_HasseOrdBdW_compositionalInverseSymm
import Theorems.hex_eb.hex_78.Thm_PI_HasseOrdBdW_expCongruenceExtendsToSum
import Theorems.hex_0f.hex_32.Thm_PI_HasseOrdBdW_hasseOrdBd_of
import Theorems.hex_38.hex_0f.Thm_PI_HasseOrdBdW_orthogonalSplitPolarizationVanishes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.HasseOrdBd :=
  PI.HasseOrdBdW.hasseOrdBd_of PI.HasseOrdBdW.compositionalInverseSymm PI.HasseOrdBdW.orthogonalSplitPolarizationVanishes PI.HasseOrdBdW.addPreservesExpCongruence
    PI.HasseOrdBdW.expCongruenceExtendsToSum
