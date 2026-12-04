-- Prove2me | solution 1 for GlobalTheory.ArtinSchreierTilt.tiltDiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:12:20.718966+00:00
-- url     : https://prove2.me/submissions/176ea9d9-c9b3-4927-9a3e-b0c7ad5a0eba

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_bb.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASWitt
import Definitions.hex_19.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASRoot
import Definitions.hex_70.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASSmall
import Definitions.hex_2d.hex_0e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASGlue
import Definitions.hex_e5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneSurjectiveWittTilt
import Theorems.hex_84.hex_78.Thm_GlobalTheory_ArtinSchreierTilt_Div_dvd_of_val_le
import Theorems.hex_c7.hex_9e.Thm_GlobalTheory_ArtinSchreierTilt_isAdicComplete_OC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSchreierTilt
open Formalism.BasicNotions.Loc
namespace GlobalTheory.ArtinSchreierTilt
theorem _root_.solution : PI.ArtSch.TiltDiv := by
  intro l _ x y h
  have := isAdicComplete_OC (p := l)
  exact Div.dvd_of_val_le (PadicComplexInt.integers l) x y h
end GlobalTheory.ArtinSchreierTilt
