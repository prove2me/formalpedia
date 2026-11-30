-- Prove2me | solution 1 for Auto.aux_aToLambda.rankOneFactor_transformedFunctions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:40:10.381384+00:00
-- url     : https://prove2.me/submissions/f83c0f36-b00a-42be-b475-512170c18fb9

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_72.hex_df.Thm_Auto_aux_aToLambda_transformedFunctions_concat
public import Theorems.hex_78.hex_82.Thm_Auto_aux_aToLambda_prismIndex_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (x : RealVector (d + 1)) (r : ℝ) :
    aux_rankOneFactor (d + 1) (by omega) phi (transformedFunctions f) x r =
      rawTwistedFactor phi f (-x) (r + coordinateSum x) := by
  unfold aux_rankOneFactor rawTwistedFactor
  congr 1
  apply Fintype.prod_congr
  intro i
  rw [prismIndex_one]
  rw [transformedFunctions_concat]
end Auto.aux_aToLambda
