-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.u3upPf_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:36:30.511956+00:00
-- url     : https://prove2.me/submissions/b328c43e-bf26-461e-931c-86feb6895bfe

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_2d.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_NinLamPf
import Definitions.hex_4e.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GamPiPf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Theorems.hex_a0.hex_08.Thm_Formalism_MainNotions_N_Ln34_u3upPf_ofR
import Theorems.hex_d4.hex_67.Thm_Formalism_MainNotions_N_Ln34_gamPiCondition
import Theorems.hex_1d.hex_da.Thm_Formalism_MainNotions_N_Ln34_ninlam_pf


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hMF : ModelFStep) (hW : WStep) : UpSlotHypothesis := by
  intro D HW F Cm CA CB CK hA
  exact u3upPf_ofR D HW (hMF D HW F Cm CA CB CK hA) (hW D HW F Cm CA CB CK hA)
    (ninlam_pf D HW F Cm CA CB CK hA) (gamPiCondition D HW F Cm CA CB CK hA)
end Formalism.MainNotions.N.Ln34
