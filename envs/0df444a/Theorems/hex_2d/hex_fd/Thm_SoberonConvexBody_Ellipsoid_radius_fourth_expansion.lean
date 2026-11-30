-- Prove2me | Theorems.hex_2d.hex_fd.Thm_SoberonConvexBody_Ellipsoid_radius_fourth_expansion
-- name    : SoberonConvexBody.Ellipsoid.radius_fourth_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:34.12232+00:00
-- url     : https://prove2.me/theorems/2dfd3df7-5ac8-4809-b092-0f3f4f94706e
-- title:
--   Ellipsoid: radius fourth expansion
-- statement:
--   The complete pointwise expansion, uniform over the sphere.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L194-L225
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L194-L225

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.radius_fourth_expansion (e : E4 ≃ₗ[Real] E4) (t : E4) (beta : Real)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/800)
    (he : forall x, norm (e x-x) ≤ beta*norm x) (ht : norm t ≤ beta)
    (u : UnitSphere) :
    |radius e t u ^ 4 -
      (1+4*inner Real (u : E4) (e (u : E4)-(u : E4))-4*inner Real (u : E4) t)|
      ≤ 13000*beta^2 := by sorry
