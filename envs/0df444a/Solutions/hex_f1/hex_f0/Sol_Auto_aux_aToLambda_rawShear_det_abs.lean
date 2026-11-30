-- Prove2me | solution 1 for Auto.aux_aToLambda.rawShear_det_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:21:25.711135+00:00
-- url     : https://prove2.me/submissions/ca06788a-b548-493f-90a8-b340471b073c

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_8e.hex_3c.Thm_Auto_aux_aToLambda_rawShear_det_sq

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
theorem _root_.solution (i : Fin n) :
    |LinearMap.det (rawShearLinearEquiv i).toLinearMap| = 1 := by
  have hsq := rawShear_det_sq i
  have habssq : |LinearMap.det (rawShearLinearEquiv i).toLinearMap| ^ 2 = 1 := by
    rw [sq_abs, hsq]
  nlinarith [abs_nonneg (LinearMap.det (rawShearLinearEquiv i).toLinearMap)]
end Auto.aux_aToLambda
