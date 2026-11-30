-- Prove2me | solution 1 for GlobalTheory.T.NilpotentLeftRule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:40:28.761153+00:00
-- url     : https://prove2.me/submissions/4b4e3f6a-b780-47e6-bab8-93c3f1905ad9

import Mathlib
import Definitions.hex_41.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentLeftRule
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_a3.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentLeftRuleStatement
import Theorems.hex_df.hex_4f.Thm_GlobalTheory_CompanionTheory_PathCoef_leftRule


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
theorem _root_.solution : CompanionTheory.RgExh.Dec.N.LeftRule := by
  first | exact @GlobalTheory.CompanionTheory.PathCoef.leftRule | exact GlobalTheory.CompanionTheory.PathCoef.leftRule | (intros; apply GlobalTheory.CompanionTheory.PathCoef.leftRule <;> assumption)
end _root_.GlobalTheory.T
