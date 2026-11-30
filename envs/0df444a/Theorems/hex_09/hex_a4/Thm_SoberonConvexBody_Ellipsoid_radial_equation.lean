-- Prove2me | Theorems.hex_09.hex_a4.Thm_SoberonConvexBody_Ellipsoid_radial_equation
-- name    : SoberonConvexBody.Ellipsoid.radial_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:11:39.742388+00:00
-- url     : https://prove2.me/theorems/09a45d92-6d72-5c4a-aa3e-ec972de84ad5
-- title:
--   Ellipsoid: radial equation
-- statement:
--   The Ellipsoid construction uses the radial equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L70-L77
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L70-L77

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

theorem SoberonConvexBody.Ellipsoid.radial_equation (e : E4 ≃ₗ[Real] E4) (t : E4) (u : UnitSphere) (r : Real) :
    norm (e.symm (r • (u : E4)+t))^2 =
      coeffA e u*r^2+2*coeffB e t u*r+coeffC e t := by sorry
