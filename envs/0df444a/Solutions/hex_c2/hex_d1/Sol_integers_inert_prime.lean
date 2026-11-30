-- Prove2me | solution 1 for integers_inert_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:21.748967+00:00
-- url     : https://prove2.me/submissions/bbc49653-57b2-4394-81ae-4e6b84528263

import Mathlib
import Definitions.hex_90.hex_c3.Def_Formalism_PeriodIntegrals_OkpInert
import Definitions.hex_89.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_OkpInertMain
import Definitions.hex_73.hex_34.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OkpInert
import Theorems.hex_80.hex_ef.Thm_PI_OkpW_okpInert_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.OkpInert := PI.OkpW.okpInert_main
