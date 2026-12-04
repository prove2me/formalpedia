-- Prove2me | solution 2 for Formalism.MainNotions.UnusedSlot80.splitting_of_polar_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:56.405575+00:00
-- url     : https://prove2.me/submissions/04a61d8f-362b-4c8a-9fa9-8ba4014df16b

import Definitions.hex_53.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfLiteratureExactness
import Definitions.hex_49.hex_65.Def_Formalism_SharpRestriction_LevelLetterCocycles_PolarToPoleOfCtx
import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfPolarShape
import Theorems.hex_2a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Split_polarToPoleL_of
import Theorems.hex_96.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_Split_splitShapeL_of_pieces
import Theorems.hex_f7.hex_fc.Thm_Formalism_MainNotions_UnusedSlot80_splitting_of_literature_exactness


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hA : AdmSplitA D HW F Cm) (hArc : AdmArcA D HW F Cm)
    (h6 : Formalism.MainNotions.DeltaInvariantLattices.P6 D HW F) (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (hTr : Formalism.MainNotions.LiftingTheory.ExistsUnitClasses D HW F)
    (hWX : Formalism.MainNotions.LiftingTheory.WachKillsQuotients D HW F) (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F)
    (hSP : Split.SplitPolarL D HW) : SplittingArcLifting D HW F Cm :=
  splitting_of_literature_exactness D HW F Cm hA h6 hH hTr hWX hFont
    (Split.splitShapeL_of_pieces D HW hSP (Split.polarToPoleL_of D HW F Cm hArc))
end Formalism.MainNotions.UnusedSlot80
