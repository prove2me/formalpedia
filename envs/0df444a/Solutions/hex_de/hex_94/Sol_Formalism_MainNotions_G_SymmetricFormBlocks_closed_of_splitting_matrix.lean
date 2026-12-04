-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_splitting_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:02.181481+00:00
-- url     : https://prove2.me/submissions/ef918646-cbc6-47d8-9529-d132bba99f32

import Definitions.hex_7e.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalSplitting
import Definitions.hex_1e.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodLeSmallMat
import Definitions.hex_74.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfSplittingMatrix
import Theorems.hex_06.hex_6b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_orthogonal_splitting
import Theorems.hex_9d.hex_15.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_goodLeSmall_of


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hS : OrthSplit) (hM : GoodLeSmallMat) (h : RestWinE D) :
    Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D :=
  closed_of_orthogonal_splitting D hS (goodLeSmall_of hM) h
end Formalism.MainNotions.G.SymmetricFormBlocks
