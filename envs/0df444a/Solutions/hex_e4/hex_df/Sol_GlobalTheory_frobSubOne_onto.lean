-- Prove2me | solution 1 for GlobalTheory.frobSubOne_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:32:57.719482+00:00
-- url     : https://prove2.me/submissions/e3972d8e-5c7e-472b-9b8a-a90977afdff5

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_bb.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASWitt
import Definitions.hex_19.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASRoot
import Definitions.hex_70.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASSmall
import Definitions.hex_2d.hex_0e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASGlue
import Definitions.hex_e5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneSurjectiveWittTilt
import Theorems.hex_c6.hex_1d.Thm_GlobalTheory_ArtinSchreierTilt_tiltDiv
import Theorems.hex_61.hex_5e.Thm_PI_ArtSch_main_of
import Theorems.hex_21.hex_95.Thm_rootModP_holds
import Theorems.hex_d5.hex_60.Thm_smallSurjective
import Theorems.hex_f5.hex_12.Thm_tiltSurjectiveOfParts
import Theorems.hex_d5.hex_ae.Thm_witt_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Formalism.MainNotions.ElementDenominator.ArtinSchreierWittOnto := by
  intro l _ x
  exact PI.ArtSch.main_of witt_lift
    (tiltSurjectiveOfParts rootModP_holds ArtinSchreierTilt.tiltDiv smallSurjective) l x
end GlobalTheory
