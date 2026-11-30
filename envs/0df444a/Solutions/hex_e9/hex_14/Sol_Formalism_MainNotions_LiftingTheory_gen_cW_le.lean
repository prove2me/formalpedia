-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gen_cW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:03:24.481304+00:00
-- url     : https://prove2.me/submissions/522df79f-a67b-4608-9fef-3990c210cbae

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
theorem _root_.solution (l H : ℕ) (hl : 3 ≤ l) :
    (Formalism.RepresentationBoundsCohomology.N2.cW l H : ℝ) ≤ 2 + Real.log ((H : ℝ) + 1) := by
  have hl' : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hH : (0 : ℝ) ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    linarith)
  have hlog : (1 : ℝ) ≤ Real.log l := by
    have h1 : Real.exp 1 ≤ (l : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log l := Real.log_le_log (Real.exp_pos 1) h1
  have hb : Real.logb l ((H : ℝ) + 1) ≤ Real.log ((H : ℝ) + 1) := by
    unfold Real.logb
    exact div_le_self hH hlog
  have hb0 : 0 ≤ Real.logb l ((H : ℝ) + 1) := by
    unfold Real.logb
    exact div_nonneg hH (by linarith)
  have := Nat.ceil_lt_add_one (a := 1 + Real.logb l ((H : ℝ) + 1)) (by linarith)
  unfold Formalism.RepresentationBoundsCohomology.N2.cW
  linarith
end Formalism.MainNotions.LiftingTheory
