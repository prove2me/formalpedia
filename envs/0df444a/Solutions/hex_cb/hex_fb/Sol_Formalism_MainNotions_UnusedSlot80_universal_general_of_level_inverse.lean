-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.universal_general_of_level_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:35:17.791343+00:00
-- url     : https://prove2.me/submissions/a4da417b-2231-452c-8a3b-da4318e385fb

import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneratorsOfUnits
import Definitions.hex_58.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfInverseLevels
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_c1.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfLevelInverse
import Theorems.hex_37.hex_23.Thm_Formalism_MainNotions_UnusedSlot80_universal_general_of_sections
import Theorems.hex_b5.hex_19.Thm_Formalism_MainNotions_UnusedSlot80_univSecL_of
import Theorems.hex_42.hex_07.Thm_Formalism_MainNotions_UnusedSlot80_secRestL_of
import Theorems.hex_48.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_killWinL_of
import Theorems.hex_f6.hex_cb.Thm_Formalism_MainNotions_UnusedSlot80_univGenL_of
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
    (Cm : CmpOf D.loc D.locA HW F) (hAdm : AdmUnivA D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (h15 : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm15 D)
    (hInv : AtCaseA fun l _ K LL hG => Formalism.MainNotions.UnusedSlot80.CutU.InvLevCore ((HW l).W K 1 LL hG)) :
    UniversalComponentCaseA D HW F Cm := by
  exact Formalism.MainNotions.UnusedSlot80.universal_general_of_sections (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (h15) (Formalism.MainNotions.UnusedSlot80.univSecL_of (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (Formalism.MainNotions.UnusedSlot80.secRestL_of (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (Formalism.MainNotions.UnusedSlot80.killWinL_of (D) (HW) (F) (Cm) (hAdm) (h9) (hInv)))) (Formalism.MainNotions.UnusedSlot80.univGenL_of (D) (HW) (F) (Cm) (hAdm) (h9) (hInv))
