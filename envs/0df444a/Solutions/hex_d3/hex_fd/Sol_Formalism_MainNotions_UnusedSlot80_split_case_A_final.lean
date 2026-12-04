-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.split_case_A_final
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:02:31.041568+00:00
-- url     : https://prove2.me/submissions/590a4df5-9a75-44b0-b451-397026848c6c

import Definitions.hex_95.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrobeniusLevels
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_6c.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesFinal
import Theorems.hex_ab.hex_e8.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_memCritL_of
import Theorems.hex_e1.hex_45.Thm_Formalism_MainNotions_UnusedSlot80_lev0MprL_of
import Theorems.hex_90.hex_9f.Thm_Formalism_MainNotions_UnusedSlot80_split_case_A_of_hypotheses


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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hA : AdmSplitA D HW F Cm) (hArc : AdmArcA D HW F Cm) (h1f : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeFreeGlobal D HW F)
    (h6 : Formalism.MainNotions.DeltaInvariantLattices.P6 D HW F) (hWX : Formalism.MainNotions.LiftingTheory.WachKillsQuotients D HW F) (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F)
    (h23 : Formalism.MainNotions.LiftingTheory.adm23 D HW F) (h17 : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm9 D) (h11 : Formalism.MainNotions.RamifiedCoefficientChains.adm11 D) :
    SplittingArcLifting D HW F Cm :=
  split_case_A_of_hypotheses D HW F Cm hA hArc hArc.2.1 h6 hArc.2.2.2.1 hArc.2.2.2.2.1 hArc.2.2.2.2.2.1 hWX hFont h23 h17
    (lev0MprL_of D HW F Cm hArc
      (Formalism.MainNotions.N.Pv.LocalLengthBound.memCritL_of D HW F Cm h1f hArc.1 hArc.2.1 hArc.2.2.1 hArc.2.2.2.1 h11))
end Formalism.MainNotions.UnusedSlot80
