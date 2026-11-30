-- Prove2me | solution 1 for Auto.aux_measurePreserving_coordinateSumShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:25:33.512129+00:00
-- url     : https://prove2.me/submissions/1314a1f7-d344-491f-bc9c-c61471dc9942

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving
      (fun q : RealVector d × ℝ => (q.1, q.2 - coordinateSum q.1))
    ((volume : Measure (RealVector d)).prod (volume : Measure ℝ))
    ((volume : Measure (RealVector d)).prod (volume : Measure ℝ)) := by
  refine MeasurePreserving.skew_product
    (μa := (volume : Measure (RealVector d))) (μb := (volume : Measure (RealVector d)))
    (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
    (f := id) (g := fun p t => t - coordinateSum p)
    (MeasurePreserving.id (volume : Measure (RealVector d))) ?_ ?_
  · have hsum : Continuous (fun q : RealVector d × ℝ => coordinateSum q.1) :=
      (aux_continuous_coordinateSum d).comp continuous_fst
    exact (continuous_snd.sub hsum).measurable
  · filter_upwards [] with p
    simpa [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-coordinateSum p)).map_eq
end Auto
