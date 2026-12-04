-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.splitting_of_polar_shape
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:35:05.255784+00:00
-- url     : https://prove2.me/submissions/666b5864-f77c-4d71-aa84-e7549d1a6054

import Definitions.hex_53.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfLiteratureExactness
import Definitions.hex_49.hex_65.Def_Formalism_SharpRestriction_LevelLetterCocycles_PolarToPoleOfCtx
import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfPolarShape
import Theorems.hex_92.hex_b4.Thm_Formalism_MainNotions_UnusedSlot80_splitting_general_of_exactness
import Theorems.hex_a7.hex_67.Thm_Formalism_MainNotions_UnusedSlot80_ddExactL_of_litFont
import Theorems.hex_96.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_Split_splitShapeL_of_pieces
import Theorems.hex_2a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Split_polarToPoleL_of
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
theorem solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hA : AdmSplitA D HW F Cm) (hArc : AdmArcA D HW F Cm)
    (h6 : Formalism.MainNotions.DeltaInvariantLattices.P6 D HW F) (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (hTr : Formalism.MainNotions.LiftingTheory.ExistsUnitClasses D HW F)
    (hWX : Formalism.MainNotions.LiftingTheory.WachKillsQuotients D HW F) (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F)
    (hSP : Split.SplitPolarL D HW) : SplittingArcLifting D HW F Cm := by
  exact Formalism.MainNotions.UnusedSlot80.splitting_general_of_exactness (D) (HW) (F) (Cm) (hA) (h6) (hH) (hTr) (hWX) (Formalism.MainNotions.UnusedSlot80.ddExactL_of_litFont (D) (HW) (F) (hFont)) (Formalism.MainNotions.UnusedSlot80.Split.splitShapeL_of_pieces (D) (HW) (hSP) (Formalism.MainNotions.UnusedSlot80.Split.polarToPoleL_of (D) (HW) (F) (Cm) (hArc)))
