-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.levels_pro_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:45:07.657284+00:00
-- url     : https://prove2.me/submissions/6708cb43-0baa-49d9-a688-f9b8a9072f4a

import Definitions.hex_32.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocalEnd
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Theorems.hex_ae.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_local_endomorphism_continuous
import Theorems.hex_d1.hex_f2.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_levels_pro_g_of_continuity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution : Link4p := ProGW.levels_pro_g_of_continuity local_endomorphism_continuous
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
