-- Prove2me | solution 1 for Auto.aux_aToLambda.transformedFunctions_eLpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:44:03.432008+00:00
-- url     : https://prove2.me/submissions/5b241003-9261-441f-9b65-45696e7cd3d6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_36.hex_18.Thm_Auto_aux_aToLambda_coordinateToEuclidean_measurePreserving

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
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (i : Fin (d + 1)) (p : ℝ≥0∞) :
    eLpNorm (transformedFunctions f i) p volume = eLpNorm (f i) p volume := by
  change eLpNorm ((f i) ∘ coordinateToEuclidean d i) p volume =
    eLpNorm (f i) p volume
  exact eLpNorm_comp_measurePreserving (f i).continuous.aestronglyMeasurable
    (coordinateToEuclidean_measurePreserving d i)
end Auto.aux_aToLambda
