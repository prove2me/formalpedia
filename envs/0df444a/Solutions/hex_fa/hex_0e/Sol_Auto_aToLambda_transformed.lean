-- Prove2me | solution 1 for Auto.aToLambda_transformed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:39.140449+00:00
-- url     : https://prove2.me/submissions/653dd2a5-be0d-4599-a5bb-dd270e50753c

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_f7.hex_a8.Thm_Auto_aux_aToLambda_explicit

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda
namespace Auto
theorem _root_.solution {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ^ 2 =
      ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (fun y ↦ phi (y.1 0) * phi (y.2 0))
          (fun i x ↦ transformedFunctions f i x)) := by
  simpa using aux_aToLambda_explicit phi f
end Auto
