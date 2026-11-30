-- Prove2me | solution 1 for beta_mod_iota_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:43:13.434945+00:00
-- url     : https://prove2.me/submissions/fd782d86-2822-4c8b-b28a-7460ee0d62d3

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_1e.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_BetaModXOfIota
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
import Definitions.hex_e7.hex_6d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaModX
import Theorems.hex_76.hex_cd.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_iota_surjective_holds
import Theorems.hex_a5.hex_a2.Thm_PI_UnitaryGroupMassFormula_BetaModX_betaModX_of_iota


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) : PI.ScalPairs.BetaL D u u' :=
  PI.UnitaryGroupMassFormula.BetaModX.betaModX_of_iota PI.UnitaryGroupMassFormula.BetaModX.Iota.iota_surjective_holds D u u'
