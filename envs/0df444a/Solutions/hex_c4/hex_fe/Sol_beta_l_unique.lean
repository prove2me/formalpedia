-- Prove2me | solution 1 for beta_l_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:06:01.129442+00:00
-- url     : https://prove2.me/submissions/6b0544ed-2af3-4287-ad52-1f421852c463

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_1a.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_BetaLUniqOfAnisoEigen
import Definitions.hex_1a.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EigenvalueLastLineOne
import Definitions.hex_60.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaLUniq
import Theorems.hex_dc.hex_60.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of_aniso_eigen
import Theorems.hex_74.hex_35.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_eigenvalue_last_line_eq_one
import Theorems.hex_bf.hex_b7.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_weight_space_anisotropic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.BetaLUniq :=
  PI.UnitaryGroupMassFormula.BetaLUniq.betaLUniq_of_aniso_eigen PI.UnitaryGroupMassFormula.BetaLUniq.weight_space_anisotropic
    PI.UnitaryGroupMassFormula.BetaLUniq.eigenvalue_last_line_eq_one
