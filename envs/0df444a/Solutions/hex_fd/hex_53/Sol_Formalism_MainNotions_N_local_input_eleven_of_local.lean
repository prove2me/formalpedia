-- Prove2me | solution 1 for Formalism.MainNotions.N.local_input_eleven_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:16:26.511404+00:00
-- url     : https://prove2.me/submissions/8e61d496-75a8-4b51-a0af-fcb5327bd316

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_2c.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LocalInputFourteenOfLocal
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_DeltaInvariantLattices_gamma_semisimple_local_of_consequences
import Theorems.hex_ef.hex_0b.Thm_Formalism_MainNotions_N_consistency_of_local_package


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
    Formalism.MainNotions.LiftingTheory.adm11 D HW F := by
  unfold Formalism.MainNotions.LiftingTheory.adm11
  exact Formalism.MainNotions.DeltaInvariantLattices.gamma_semisimple_local_of_consequences (consistency_of_local_package D HW F Cm h56)
end Formalism.MainNotions.N
