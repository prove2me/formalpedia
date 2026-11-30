-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhFin.simpleDistinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:45.482402+00:00
-- url     : https://prove2.me/submissions/a34f69a7-cf6b-4934-9b93-0e9646c5031d

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_7e.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SimpleDistinct
import Theorems.hex_d7.hex_a2.Thm_GlobalTheory_CompanionTheory_RgExhFin_simplePath_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFin
open CompanionTheory.RgExh
namespace GlobalTheory.CompanionTheory.RgExhFin
theorem _root_.solution : CompanionTheory.RgExh.Fin.SimpleDistinct := by
  unfold CompanionTheory.RgExh.Fin.SimpleDistinct
  intro n χ ss hp hall r s hrs
  by_contra hne
  exact simplePath_ne ss χ hp r s hne (Or.inl (hall r)) hrs
end GlobalTheory.CompanionTheory.RgExhFin
