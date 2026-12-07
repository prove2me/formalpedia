-- Prove2me | solution 2 for GlobalTheory.WBlockExists.realPlaceFunctionBlockExists_of_bessel_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:33:49.005583+00:00
-- url     : https://prove2.me/submissions/b57f56e7-4b0e-4c32-8768-ad0ca00d2fbc

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_0e.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFromLoc
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_46.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NUnimodLoc
import Definitions.hex_9a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapBigOfComparison
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WlocExistsReal
import Definitions.hex_de.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFunctionBlockExistsOfBesselCoef
import Theorems.hex_a8.hex_5c.Thm_GlobalTheory_WBlockExists_nUnimodLoc
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_SG_Pf_WFL_locHNProps_holds
import Theorems.hex_ee.hex_56.Thm_Formalism_L2_SG_Pf_WFL_weighted_block_exists_of_local_data
import Theorems.hex_ed.hex_26.Thm_GlobalTheory_GapAtRealPlaces_gapBigOfGapHyp
import Theorems.hex_7a.hex_5d.Thm_GlobalTheory_wlocExists_real
import Theorems.hex_c0.hex_b5.Thm_quotient_product_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open GlobalTheory GlobalTheory.WBlockExists
namespace GlobalTheory.WBlockExists
theorem _root_.solution : BesselNVGap → CoefWeightedLoc → ∀ D : D7, GlobalTheory.St.WBlkExists D :=
  fun hB hCW D =>
    Formalism.L2.SG.Pf.WFL.weighted_block_exists_of_local_data quotient_product_compact Formalism.L2.SG.Pf.WFL.locHNProps_holds nUnimodLoc D hB hCW
      GlobalTheory.wlocExists_real (GlobalTheory.GapAtRealPlaces.gapBigOfGapHyp D)
end GlobalTheory.WBlockExists
