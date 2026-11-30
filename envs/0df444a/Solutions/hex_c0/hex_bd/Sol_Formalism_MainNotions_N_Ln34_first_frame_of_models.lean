-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.first_frame_of_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:19.52144+00:00
-- url     : https://prove2.me/submissions/510b9ef3-66b6-46e3-95e8-edfe41533443

import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_12.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionHypothesis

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hL : FirstFrameOfModels) (hML : ModelLStep) :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (CA CB CK : ℝ),
      DdRFull D → DiRank D HW F Cm → Adm1 D HW F Cm CA CB CK → modelFR D HW → u1R D HW :=
  fun D HW F Cm CA CB CK hd hr hA hMF => hL D HW F Cm hA.1 hd hr (hML D HW F Cm CA CB CK hA) hMF
end Formalism.MainNotions.N.Ln34
