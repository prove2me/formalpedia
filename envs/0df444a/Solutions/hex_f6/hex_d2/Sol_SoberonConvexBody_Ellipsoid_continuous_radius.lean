-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.continuous_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:36.856764+00:00
-- url     : https://prove2.me/submissions/34439891-2b31-4c5d-bbdd-a6326ff4d1ce

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Theorems.hex_34.hex_6f.Thm_SoberonConvexBody_Ellipsoid_coeffA_pos
import Theorems.hex_70.hex_b1.Thm_SoberonConvexBody_Ellipsoid_continuous_coeffA
import Theorems.hex_ef.hex_50.Thm_SoberonConvexBody_Ellipsoid_continuous_coeffB

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4) : Continuous (radius e t) := by
  unfold radius EllipsoidScalar.positiveRoot
  refine Continuous.div ?_ (continuous_coeffA e) (fun u => (coeffA_pos e u).ne')
  exact (((continuous_coeffB e t).pow 2).add ((continuous_coeffA e).mul continuous_const)).sqrt.sub (continuous_coeffB e t)
end SoberonConvexBody.Ellipsoid
