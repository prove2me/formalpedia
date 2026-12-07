-- Prove2me | solution 2 for Auto.aux_singlyCancellativeB2Reorder_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:37.177771+00:00
-- url     : https://prove2.me/submissions/a5de1052-2833-4cc9-ad01-34183ebc3163

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
theorem solution (k d : ℕ)
    (y : RealVector k × RealVector k) (t : ℝ) (x : RealVector d) :
    aux_singlyCancellativeB2Reorder k d (y, (t, x)) = ((y, x), t) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
