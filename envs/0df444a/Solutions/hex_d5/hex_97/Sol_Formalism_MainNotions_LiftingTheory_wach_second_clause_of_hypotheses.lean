-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.wach_second_clause_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:52.9248+00:00
-- url     : https://prove2.me/submissions/b21aa393-2cad-4c10-a055-d4f5e2d8f9d1

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_e9.hex_8e.Thm_Formalism_MainNotions_LiftingTheory_exists_gen
import Theorems.hex_a8.hex_ab.Thm_Formalism_MainNotions_LiftingTheory_coreWX_of
import Theorems.hex_ce.hex_20.Thm_Formalism_MainNotions_LiftingTheory_wach_second_of_generator
import Theorems.hex_82.hex_81.Thm_Formalism_RepresentationBoundsCohomology_N2_descent_cost_all
import Theorems.hex_b5.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters
import Theorems.hex_c5.hex_24.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters_extended
import Theorems.hex_54.hex_70.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_and_w_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.RepresentationBoundsCohomology.N2 (GBase GPair IsGen Letters lagrange_and_w_all descent_cost_all dual_w_by_letters dual_w_by_letters_extended cost cW)
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h5 : adm5 D HW F) (h9 : adm9 D HW F) (h16 : adm16 D HW F) (hJ : opnJumpsQuot D HW F)
    (hB : opnPhiBasis D HW F) (hI : opnPhiLinInj D HW F) : WachExponentRecursionAll D HW F := by
  intro l _ K s LL hg hA
  obtain ⟨g, z, hz, hgen⟩ := exists_gen D HW F h9 l K s LL hg hA
  exact wach_second_of_generator _ ((D.loc l).PD_p K) g z hz hgen (coreWX_of _ (h16 l K s LL hg))
    (h5 l K s LL hg) (hJ l K s LL hg hA) (hB l K s LL hg hA) (hI l K s LL hg hA) hA
end Formalism.MainNotions.LiftingTheory
