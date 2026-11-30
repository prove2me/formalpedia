-- Prove2me | solution 2 for SoberonConvexBody.Ellipsoid.radius_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:52.759151+00:00
-- url     : https://prove2.me/submissions/4373a360-93fe-4528-9b83-510f9b04d38e

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Theorems.hex_34.hex_6f.Thm_SoberonConvexBody_Ellipsoid_coeffA_pos
import Theorems.hex_e4.hex_5f.Thm_SoberonConvexBody_EllipsoidScalar_positiveRoot_pos


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4)
    (ht : coeffC e t < 1) (u : UnitSphere) : 0 < radius e t u :=
  EllipsoidScalar.positiveRoot_pos _ _ _ (coeffA_pos e u) ht
end SoberonConvexBody.Ellipsoid
