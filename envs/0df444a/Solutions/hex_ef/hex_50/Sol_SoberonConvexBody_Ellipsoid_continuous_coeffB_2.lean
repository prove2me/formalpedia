-- Prove2me | solution 2 for SoberonConvexBody.Ellipsoid.continuous_coeffB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:48.39775+00:00
-- url     : https://prove2.me/submissions/1aa3c226-0d9e-4556-9441-e401737f268d

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Theorems.hex_75.hex_82.Thm_LinearEquiv_continuous

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4) : Continuous (coeffB e t) :=
  (e.symm.continuous.comp continuous_subtype_val).inner continuous_const
end SoberonConvexBody.Ellipsoid
