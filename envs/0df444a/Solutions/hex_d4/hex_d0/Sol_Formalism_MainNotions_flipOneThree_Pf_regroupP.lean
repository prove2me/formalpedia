-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.regroupP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:22.539175+00:00
-- url     : https://prove2.me/submissions/cd07b2c3-696b-4dc6-8885-4f0867b5faa9

import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_2c.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeightFacts
import Theorems.hex_36.hex_8e.Thm_Formalism_MainNotions_flipOneThree_Pf_KP_regroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : RegroupP := fun _ _ _ _ _ _ _ _ _ N y hy => KP.regroup N y hy
end Formalism.MainNotions.flipOneThree.Pf
