-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.continuous_coeffB
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:28.528351+00:00
-- url     : https://prove2.me/submissions/13d446c6-0d44-4681-b23a-925cbdf3b862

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
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4) : Continuous (coeffB e t)  := by
  unfold SoberonConvexBody.Ellipsoid.coeffB
  have h : Continuous e.symm.toLinearMap := LinearMap.continuous_of_finiteDimensional _
  exact Continuous.inner (h.comp continuous_subtype_val) continuous_const

