-- Prove2me | solution 1 for GlobalTheory.GapAtRealPlaces.gapBigOfGapHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:37:26.849328+00:00
-- url     : https://prove2.me/submissions/302f0833-3587-4c03-bfeb-1dee26bd5d08

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_0f.hex_7a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScGapBig
import Definitions.hex_13.hex_01.Def_Formalism_PeriodIntegrals_ScGapBig
import Definitions.hex_9a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapBigOfComparison
import Theorems.hex_d8.hex_1c.Thm_GlobalTheory_GapAtRealPlaces_gapBig_of_comparison
import Theorems.hex_e6.hex_7e.Thm_scGapBig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open GlobalTheory GlobalTheory.GapAtRealPlaces
namespace GlobalTheory.GapAtRealPlaces
theorem _root_.solution : ∀ D : D7, GapBigOfGapHyp D := by
  intro D
  exact gapBig_of_comparison scGapBig D
end GlobalTheory.GapAtRealPlaces
