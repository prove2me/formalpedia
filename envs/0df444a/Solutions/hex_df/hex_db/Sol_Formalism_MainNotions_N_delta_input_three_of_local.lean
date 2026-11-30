-- Prove2me | solution 1 for Formalism.MainNotions.N.delta_input_three_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:39.000735+00:00
-- url     : https://prove2.me/submissions/fee3fc08-c6c8-4bfe-8ebc-2aa4e204c91f

import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
import Theorems.hex_07.hex_0d.Thm_Formalism_MainNotions_N_lemma_three_of_local_package


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h56 : Formalism.MainNotions.DeltaInvariantLattices.aux₃ D HW F Cm) :
    Formalism.MainNotions.ElementDenominator.adm3 D HW F := by
  unfold Formalism.MainNotions.ElementDenominator.adm3
  exact lemma_three_of_local_package D HW F Cm h56
end Formalism.MainNotions.N
