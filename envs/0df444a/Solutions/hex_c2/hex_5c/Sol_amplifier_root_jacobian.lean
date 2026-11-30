-- Prove2me | solution 1 for amplifier_root_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:50.862021+00:00
-- url     : https://prove2.me/submissions/de731878-ed70-4999-9565-0be93797c557

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_e7.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootJac
import Theorems.hex_94.hex_84.Thm_PI_AmpRootJacW_rootJac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.AmpRoot.RootJac := PI.AmpRootJacW.rootJac
