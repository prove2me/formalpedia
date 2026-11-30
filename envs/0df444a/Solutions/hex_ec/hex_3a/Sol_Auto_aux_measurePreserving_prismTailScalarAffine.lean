-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismTailScalarAffine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:03.413888+00:00
-- url     : https://prove2.me/submissions/e9e7a795-b4c5-4a75-b5a9-9b56ec2f547f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_6e.hex_18.Thm_Auto_aux_measurePreserving_scalarAffine

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) (s : ℝ)
    (a : RealVector k) :
    MeasurePreserving
      (fun p : ℝ × RealVector d =>
        (s - coordinateSum a - coordinateSum p.2 - p.1, p.2)) volume volume := by
  exact aux_measurePreserving_scalarAffine d
    (fun t => s - coordinateSum a - coordinateSum t)
    ((continuous_const.sub continuous_const).sub (aux_continuous_coordinateSum d))
end Auto
