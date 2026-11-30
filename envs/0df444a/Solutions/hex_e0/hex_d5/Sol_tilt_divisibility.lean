-- Prove2me | solution 1 for tilt_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:20.714504+00:00
-- url     : https://prove2.me/submissions/5e31a9f9-9219-4a18-852e-888778c5890e

import Mathlib
import Definitions.hex_aa.hex_a1.Def_Formalism_PeriodIntegrals_ArtSch
import Definitions.hex_df.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TiltedDivisibility_TiltDivOfGeneral
import Definitions.hex_5c.hex_7e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TiltDivisibility
import Theorems.hex_5a.hex_e4.Thm_PI_ArtSch_tiltDiv_of_general


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.ArtSch.TiltDiv := PI.ArtSch.tiltDiv_of_general
