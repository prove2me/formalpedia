-- Prove2me | solution 1 for Formalism.MainNotions.ArcLiftingSetup.killerVal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:49.747504+00:00
-- url     : https://prove2.me/submissions/5f1e8779-5f4c-43ba-99a5-a7dfdb8a4c20

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Theorems.hex_58.hex_33.Thm_Formalism_WindowSums_arc_KillerVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.ArcLiftingSetup
theorem _root_.solution : Formalism.WindowSums.KillerVal := Formalism.WindowSums.arc_KillerVal
end Formalism.MainNotions.ArcLiftingSetup
