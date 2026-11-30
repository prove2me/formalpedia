-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.integral_eq_zero_of_ae_odd_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:25.075625+00:00
-- url     : https://prove2.me/submissions/f5fbc92a-e9b7-4b56-a702-82279296eb11

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_af.hex_e8.Thm_SoberonConvexBody_SphereGeometry_integral_comp_sphereMap

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (e : V ≃ₗᵢ[Real] V) (f : UnitSphere -> Real)
    (h : ∀ᵐ u ∂ sphereVolume, f (sphereMap e u) = -f u) :
    (∫ u, f u ∂ sphereVolume) = 0 := by
  have he := integral_comp_sphereMap e f
  have he' := integral_congr_ae h
  rw [integral_neg] at he'
  linarith
end SoberonConvexBody.SphereGeometry
