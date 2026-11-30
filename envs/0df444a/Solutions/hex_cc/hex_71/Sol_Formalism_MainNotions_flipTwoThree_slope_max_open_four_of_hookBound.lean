-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.slope_max_open_four_of_hookBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:58:09.451241+00:00
-- url     : https://prove2.me/submissions/97646239-f634-4fc9-8139-8f320f188527

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Theorems.hex_b5.hex_43.Thm_Formalism_MainNotions_flipTwoThree_slopeMaxOpen_of_hook
import Theorems.hex_5e.hex_1c.Thm_Formalism_MainNotions_flipTwoThree_slopeMaxC_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (hH : HookBound) (D : D7) (hS : ShortDual D) (hG : SlopeMaxGiven D) : SlopeMaxOpenPart D 4 := slopeMaxOpen_of_hook hH D (slopeMaxC_of D hS hG)
end Formalism.MainNotions.flipTwoThree
