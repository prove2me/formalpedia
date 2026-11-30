-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.arith_eWA_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:03:13.666123+00:00
-- url     : https://prove2.me/submissions/97a0bf4e-aff6-4e3f-b5c8-a6dcbdf9b902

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
theorem _root_.solution (l : ℕ) (hl : 2 ≤ l) {H H' : ℕ} (h : H ≤ H') : eWA l H ≤ eWA l H' := by
  unfold eWA
  apply Nat.floor_mono
  have hl' : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hH : (H : ℝ) ≤ (H' : ℝ) := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have h1 : (H : ℝ) * l / ((l : ℝ) - 1) ^ 2 ≤ (H' : ℝ) * l / ((l : ℝ) - 1) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hH (by positivity)
  have h2 : Real.logb l ((H : ℝ) + 1) ≤ Real.logb l ((H' : ℝ) + 1) :=
    Real.logb_le_logb_of_le hl' (by linarith) (by linarith)
  linarith
end Formalism.MainNotions.LiftingTheory
