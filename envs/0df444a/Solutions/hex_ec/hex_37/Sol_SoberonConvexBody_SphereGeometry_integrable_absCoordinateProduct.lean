-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integrable_absCoordinateProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:38.55713+00:00
-- url     : https://prove2.me/submissions/6000149f-ae5e-4cbb-af59-3f3466f0e374

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_34.hex_04.Thm_SoberonConvexBody_SphereGeometry_absCoordinateProduct_nonneg
import Theorems.hex_fa.hex_3e.Thm_SoberonConvexBody_SphereGeometry_absCoordinateProduct_le_one

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) :
    Integrable (absCoordinateProduct I) sphereVolume := by
  letI : IsFiniteMeasure sphereVolume := by
    unfold sphereVolume
    infer_instance
  apply (integrable_const (1 : Real)).mono'
  · unfold absCoordinateProduct
    fun_prop
  · exact Filter.Eventually.of_forall (fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (absCoordinateProduct_nonneg I u)]
      exact absCoordinateProduct_le_one I u)
end SoberonConvexBody.SphereGeometry
