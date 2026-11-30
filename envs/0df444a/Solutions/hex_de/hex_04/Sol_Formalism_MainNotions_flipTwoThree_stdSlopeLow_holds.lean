-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.stdSlopeLow_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:51:32.188121+00:00
-- url     : https://prove2.me/submissions/fe281668-62bd-46d3-9751-c06f6fe90ff0

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_69.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StdSlopeLow
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Theorems.hex_fe.hex_51.Thm_standard_slope_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution : StdSlopeLow := standard_slope_lower
end Formalism.MainNotions.flipTwoThree
