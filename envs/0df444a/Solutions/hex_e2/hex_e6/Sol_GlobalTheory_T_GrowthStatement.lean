-- Prove2me | solution 1 for GlobalTheory.T.GrowthStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:45:59.821789+00:00
-- url     : https://prove2.me/submissions/063ade94-23af-418d-816a-b13ad0ab7082

import Mathlib
import Definitions.hex_76.hex_d4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GrowthStatement
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_c4.hex_c5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GrowthStatementStatement
import Theorems.hex_3b.hex_e9.Thm_GlobalTheory_CompanionTheory_PathGrowth_growth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CompanionTheory.RgExh.Dec.L.Growth := by
  first | exact @GlobalTheory.CompanionTheory.PathGrowth.growth | exact GlobalTheory.CompanionTheory.PathGrowth.growth | (intros; apply GlobalTheory.CompanionTheory.PathGrowth.growth <;> assumption)
end _root_.GlobalTheory.T
