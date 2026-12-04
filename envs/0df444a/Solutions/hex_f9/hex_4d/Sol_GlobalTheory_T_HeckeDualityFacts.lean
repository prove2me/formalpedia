-- Prove2me | solution 1 for GlobalTheory.T.HeckeDualityFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:31:46.459607+00:00
-- url     : https://prove2.me/submissions/848bbd3b-8b9f-4dba-ac27-e16c6b8f7cc9

import Mathlib
import Definitions.hex_35.hex_51.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeDualityFacts
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_01.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeDualityFactsStatement
import Theorems.hex_95.hex_c7.Thm_GlobalTheory_CompanionTheory_RgExhHecke_Dual_dualFacts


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
theorem _root_.solution : CompanionTheory.RgExh.Hk.DualFacts := by
  first | exact @GlobalTheory.CompanionTheory.RgExhHecke.Dual.dualFacts | exact GlobalTheory.CompanionTheory.RgExhHecke.Dual.dualFacts | (intros; apply GlobalTheory.CompanionTheory.RgExhHecke.Dual.dualFacts <;> assumption)
end _root_.GlobalTheory.T
