-- Prove2me | Theorems.hex_23.hex_91.Thm_SoberonConvexBody_Ellipsoid_coefficient_bounds
-- name    : SoberonConvexBody.Ellipsoid.coefficient_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:11:54.55946+00:00
-- url     : https://prove2.me/theorems/2391cf9c-d3e1-5e0a-ae7b-e17bd7e114c6
-- title:
--   Ellipsoid: coefficient bounds
-- statement:
--   The Ellipsoid construction uses the coefficient bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L93-L137
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L93-L137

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

theorem SoberonConvexBody.Ellipsoid.coefficient_bounds (e : E4 ≃ₗ[Real] E4) (t : E4) (beta : Real)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/800)
    (he : forall x, norm (e x-x) ≤ beta*norm x) (ht : norm t ≤ beta)
    (u : UnitSphere) :
    |coeffA e u-1| ≤ 8*beta ∧ |coeffB e t u| ≤ 8*beta ∧
      0 ≤ coeffC e t ∧ coeffC e t ≤ (8*beta)^2 := by sorry
