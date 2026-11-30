-- Prove2me | solution 1 for Auto.aux_rv_complexTwistedAverageAtScale_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:18:51.780136+00:00
-- url     : https://prove2.me/submissions/e498a0b9-5366-4163-b0ca-0af7f1f0d2b3

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_70.hex_f7.Thm_Auto_aux_rv_complexTwistedAverage_ofReal

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (t : ℝ) (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℝ) (x : rteRealVector n) :
    complexTwistedAverageAtScale t χ (fun i y ↦ (f i y : ℂ)) x =
      (Auto.rteTwistedAverageAtScale t χ f x : ℂ) := by
  unfold complexTwistedAverageAtScale Auto.rteTwistedAverageAtScale
  exact aux_rv_complexTwistedAverage_ofReal (scaleKernel t χ) f x
end Auto
