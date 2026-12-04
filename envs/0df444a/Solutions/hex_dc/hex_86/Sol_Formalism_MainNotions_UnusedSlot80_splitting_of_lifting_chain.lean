-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.splitting_of_lifting_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:51:32.264872+00:00
-- url     : https://prove2.me/submissions/eb7ac9f6-b717-453c-b451-c4986a1f79dc

import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
import Theorems.hex_54.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_Split2_cutDataL_of
import Theorems.hex_16.hex_da.Thm_Formalism_MainNotions_UnusedSlot80_splitting_of_exactness_and_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h6 : Formalism.MainNotions.DeltaInvariantLattices.P6 D HW F) (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F)
    (hTr : Formalism.MainNotions.LiftingTheory.ExistsUnitClasses D HW F) (hWX : Formalism.MainNotions.LiftingTheory.WachKillsQuotients D HW F) (hX : Split.DDExactL D HW)
    (hS : Split.SplitShapeL D HW) : SplittingTheoremArcLifting D HW F Cm := by
  unfold SplittingTheoremArcLifting
  intro hAdm
  exact splitting_of_exactness_and_data D HW F Cm hX (Split2.cutDataL_of D HW F Cm hAdm h6 hH hTr hWX hX) hS hAdm
end Formalism.MainNotions.UnusedSlot80
