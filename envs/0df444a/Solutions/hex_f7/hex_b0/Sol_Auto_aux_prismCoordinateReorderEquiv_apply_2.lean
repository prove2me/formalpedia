-- Prove2me | solution 2 for Auto.aux_prismCoordinateReorderEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:36.500868+00:00
-- url     : https://prove2.me/submissions/b7b76120-2aed-4f24-82e1-22de2fa5d078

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
theorem solution (k d : ℕ) (u a : RealVector k)
    (s : ℝ) (t : RealVector d) :
    aux_prismCoordinateReorderEquiv k d (u, (s, (a, t))) = ((a, u), (s, t)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
