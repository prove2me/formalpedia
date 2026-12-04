-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_minimal_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:22.765712+00:00
-- url     : https://prove2.me/submissions/4be4222e-33ca-4f2b-bd45-539cc0244021

import Definitions.hex_74.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfSplittingMatrix
import Definitions.hex_ea.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthSplitOfMin
import Definitions.hex_ee.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfMinimalVector
import Theorems.hex_de.hex_94.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_splitting_matrix
import Theorems.hex_4a.hex_79.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthSplit_of_min


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hO : OrthMin) (hM : GoodLeSmallMat) (h : RestWinE D) :
    Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D :=
  closed_of_splitting_matrix D (orthSplit_of_min hO) hM h
end Formalism.MainNotions.G.SymmetricFormBlocks
