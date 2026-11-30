-- Prove2me | solution 1 for GlobalTheory.GaussMean.Trunc.cutExp_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:25:45.575766+00:00
-- url     : https://prove2.me/submissions/6d6f6e2c-e471-4b10-b660-e3b34fa66e70

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
namespace GlobalTheory.GaussMean.Trunc
theorem _root_.solution (r : ℝ) : Monotone fun k => cutExp k r := fun a b h =>
  mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone (by
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith)) (Real.exp_pos _).le
end GlobalTheory.GaussMean.Trunc
