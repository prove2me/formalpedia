-- Prove2me | solution 1 for GlobalTheory.Survey.InertPlacesGoodSet.eleven_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:19:54.856607+00:00
-- url     : https://prove2.me/submissions/6aa456d7-45b0-4313-820f-3e0355fa2508

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_InertPlacesGoodSet
import Theorems.hex_fa.hex_70.Thm_GlobalTheory_Survey_InertPlacesGoodSet_inert_jacobi
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.InertPlacesGoodSet
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Module
namespace GlobalTheory.Survey.InertPlacesGoodSet
theorem _root_.solution {D : D7} {l : ℕ} (hl : l.Prime) (h : TwistedPlaces.InertK D l) (hs : 10 ≤ D.host.splitBound) : 11 ≤ l := by
  by_contra hlt
  exact (inert_jacobi h).2.2.2 (D.host.split_small l hl (fun e => (inert_jacobi h).1 (e ▸ D.host.two_mem_small)) (by omega))
end GlobalTheory.Survey.InertPlacesGoodSet
