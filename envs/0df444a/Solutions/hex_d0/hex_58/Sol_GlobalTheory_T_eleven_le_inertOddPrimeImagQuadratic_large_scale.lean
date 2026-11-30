-- Prove2me | solution 1 for GlobalTheory.T.eleven_le_inertOddPrimeImagQuadratic_large_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:39:39.912201+00:00
-- url     : https://prove2.me/submissions/ffa3194f-542a-4635-b496-9a2eb683ab57

import Mathlib
import Definitions.hex_57.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElevenLeInertOddPrimeImagQuadraticLargeScale
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElevenLeInertOddPrimeImagQuadraticLargeScaleStatement
import Theorems.hex_d1.hex_b2.Thm_Formalism_MainNotions_SizesAt_eleven_le
import Theorems.hex_91.hex_0b.Thm_GlobalTheory_InertPrimeEleven_eleven_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ eps : ℝ, 0 < eps → ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (l : ℕ), L.sc.ez = eps → x0 ≤ L.sc.x → l.Prime → InertUnr D l → 11 ≤ l := by
  first | exact @GlobalTheory.InertPrimeEleven.eleven_le | exact GlobalTheory.InertPrimeEleven.eleven_le | (intros; apply GlobalTheory.InertPrimeEleven.eleven_le <;> assumption)
end _root_.GlobalTheory.T
