-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.absCoordinateProduct_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:16.410964+00:00
-- url     : https://prove2.me/submissions/9eb62c44-1d98-4e93-9569-d8f3b2912446

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) (u : UnitSphere) :
    absCoordinateProduct I u <= 1 := by
  apply Finset.prod_le_one
  · intro i _
    exact abs_nonneg ((u : V) i)
  · intro i _
    have h := PiLp.norm_apply_le (u : V) i
    simpa only [Real.norm_eq_abs, norm_coe] using h
end SoberonConvexBody.SphereGeometry
