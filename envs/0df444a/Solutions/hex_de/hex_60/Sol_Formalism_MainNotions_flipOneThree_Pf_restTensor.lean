-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.restTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:56:39.763417+00:00
-- url     : https://prove2.me/submissions/32d9c46c-180f-4d02-9b7c-758fc1ede130

import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_72.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestTensor
import Theorems.hex_0d.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_restLeLat
import Theorems.hex_a5.hex_3f.Thm_Formalism_MainNotions_flipOneThree_Pf_restTensor_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : RestTensor := restTensor_of restLeLat
end Formalism.MainNotions.flipOneThree.Pf
