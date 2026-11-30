-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.u3uplink_pf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:38.253305+00:00
-- url     : https://prove2.me/submissions/082a8f59-36a5-4331-a4d6-4e3c85799ba5

import Definitions.hex_ec.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionOfModels
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3uplinkPfOf
import Theorems.hex_d4.hex_67.Thm_Formalism_MainNotions_N_Ln34_gamPiCondition
import Theorems.hex_1d.hex_da.Thm_Formalism_MainNotions_N_Ln34_ninlam_pf
import Theorems.hex_a0.hex_08.Thm_Formalism_MainNotions_N_Ln34_u3upPf_ofR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hW : WStep) : UpSlotOfModels := by
  intro D HW F Cm CA CB CK hA hMF
  exact u3upPf_ofR D HW hMF (hW D HW F Cm CA CB CK hA) (ninlam_pf D HW F Cm CA CB CK hA)
    (gamPiCondition D HW F Cm CA CB CK hA)
end Formalism.MainNotions.N.Ln34
