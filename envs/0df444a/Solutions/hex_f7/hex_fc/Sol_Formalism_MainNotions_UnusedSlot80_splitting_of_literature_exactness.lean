-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.splitting_of_literature_exactness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:14:12.015539+00:00
-- url     : https://prove2.me/submissions/a0dc6e7d-81ed-443c-a2d3-cc87774d249d

import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_53.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfLiteratureExactness
import Theorems.hex_a7.hex_67.Thm_Formalism_MainNotions_UnusedSlot80_ddExactL_of_litFont
import Theorems.hex_92.hex_b4.Thm_Formalism_MainNotions_UnusedSlot80_splitting_general_of_exactness


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hA : AdmSplitA D HW F Cm) (h6 : Formalism.MainNotions.DeltaInvariantLattices.P6 D HW F) (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F)
    (hTr : Formalism.MainNotions.LiftingTheory.ExistsUnitClasses D HW F) (hWX : Formalism.MainNotions.LiftingTheory.WachKillsQuotients D HW F) (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F)
    (hS : Split.SplitShapeL D HW) : SplittingArcLifting D HW F Cm :=
  splitting_general_of_exactness D HW F Cm hA h6 hH hTr hWX (ddExactL_of_litFont D HW F hFont) hS
end Formalism.MainNotions.UnusedSlot80
