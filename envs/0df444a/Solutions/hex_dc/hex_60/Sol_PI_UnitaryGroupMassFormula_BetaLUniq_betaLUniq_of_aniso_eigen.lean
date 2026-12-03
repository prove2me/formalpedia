-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.betaLUniq_of_aniso_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:46.956154+00:00
-- url     : https://prove2.me/submissions/aa7cd370-1ed6-458b-856e-127288cd7db8

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c4.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_AgreeOnH
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
import Definitions.hex_1a.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_BetaLUniqOfAnisoEigen
import Theorems.hex_10.hex_d2.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of___fdee0ebd336f
import Theorems.hex_d0.hex_94.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_agreeOnH
import Theorems.hex_f6.hex_d9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_gram_matrix_nondegenerate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution (h3 : WAniso) (h5 : EigenvalueLastLineOne) : PI.BetaLUniq :=
  betaLUniq_of'' gram_matrix_nondegenerate agreeOnH h3 h5
end PI.UnitaryGroupMassFormula.BetaLUniq
