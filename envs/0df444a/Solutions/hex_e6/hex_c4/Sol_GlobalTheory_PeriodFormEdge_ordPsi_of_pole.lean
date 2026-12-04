-- Prove2me | solution 1 for GlobalTheory.PeriodFormEdge.ordPsi_of_pole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:21.746903+00:00
-- url     : https://prove2.me/submissions/4604152f-7b8f-436f-ba6f-889301a4440e

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Theorems.hex_81.hex_b4.Thm_GlobalTheory_PeriodFormEdge_psiIn_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodFormEdge
open ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
namespace GlobalTheory.PeriodFormEdge
theorem _root_.solution (D : DegPre R) (χ : D.X) (h : ¬ D.PsiIn χ ⊤) : ordPsi D χ = 0 := by
  unfold Formalism.L2.Pj.ordPsi
  exact le_antisymm (iSup₂_le fun n hn => absurd (psiIn_mono D χ le_top hn) h) zero_le
end GlobalTheory.PeriodFormEdge
