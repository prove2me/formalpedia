-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.radius_pos
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:31.335206+00:00
-- url     : https://prove2.me/submissions/0aeb9500-a5cc-4ad7-adf6-657e727f6ab4

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Mathlib
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4)
    (ht : coeffC e t < 1) (u : UnitSphere) : 0 < radius e t u  := by
  have ha : 0 < SoberonConvexBody.Ellipsoid.coeffA e u := by
    unfold SoberonConvexBody.Ellipsoid.coeffA
    have hu : (u : SoberonConvexBody.Tensors.E4) ≠ 0 := by
      intro h
      have := u.2
      rw [Metric.mem_sphere, dist_zero_right] at this
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have : e.symm (u : SoberonConvexBody.Tensors.E4) ≠ 0 := fun h => hu (e.symm.map_eq_zero_iff.1 h)
    have := norm_pos_iff.2 this
    positivity
  unfold SoberonConvexBody.Ellipsoid.radius SoberonConvexBody.EllipsoidScalar.positiveRoot
  apply div_pos _ ha
  have h1 : 0 < SoberonConvexBody.Ellipsoid.coeffA e u * (1 - SoberonConvexBody.Ellipsoid.coeffC e t) := mul_pos ha (by linarith)
  have h2 : |SoberonConvexBody.Ellipsoid.coeffB e t u| < Real.sqrt (SoberonConvexBody.Ellipsoid.coeffB e t u^2 + SoberonConvexBody.Ellipsoid.coeffA e u * (1 - SoberonConvexBody.Ellipsoid.coeffC e t)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [le_abs_self (SoberonConvexBody.Ellipsoid.coeffB e t u)]

