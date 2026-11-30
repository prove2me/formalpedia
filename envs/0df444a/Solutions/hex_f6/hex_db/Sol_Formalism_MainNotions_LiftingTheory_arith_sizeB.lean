-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.arith_sizeB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:34.232364+00:00
-- url     : https://prove2.me/submissions/1dce84b0-ff48-4d67-a55a-c71266863d92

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
import Theorems.hex_eb.hex_50.Thm_Formalism_MainNotions_LiftingTheory_arith_ePB_eq
import Theorems.hex_cf.hex_be.Thm_Formalism_MainNotions_LiftingTheory_arith_eWB_mono
import Theorems.hex_fe.hex_ce.Thm_Formalism_RepresentationBoundsCohomology_N2_lifting_size_bounds_all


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
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (l : ℕ) [Fact l.Prime] (s M h H : ℕ) (jumps : Finset ℤ) (hs : 1 ≤ s)
    (hM : M ≤ H) (hh : h ≤ H) (hj : ∀ a ∈ jumps, -(M : ℤ) ≤ a ∧ a ≤ h) :
    ePB l s M H jumps ≤ 32 * H * s := by
  have hS := Formalism.RepresentationBoundsCohomology.N2.lifting_size_bounds_all.2.2.2.2.1 l M h (2 * H) s jumps hs (by omega) hj
  have hmono : eWB l s H ≤ eWB l s (2 * H) := arith_eWB_mono l s (by omega)
  rw [arith_ePB_eq]
  have h1 : Formalism.RepresentationBoundsCohomology.N2.eWB l H s ≤ Formalism.RepresentationBoundsCohomology.N2.eWB l (2 * H) s := hmono
  have h2 : 16 * (2 * H) * s = 32 * H * s := by ring
  omega
end Formalism.MainNotions.LiftingTheory
