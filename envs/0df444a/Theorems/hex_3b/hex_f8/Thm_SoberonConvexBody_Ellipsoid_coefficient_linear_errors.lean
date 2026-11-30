-- Prove2me | Theorems.hex_3b.hex_f8.Thm_SoberonConvexBody_Ellipsoid_coefficient_linear_errors
-- name    : SoberonConvexBody.Ellipsoid.coefficient_linear_errors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:12:45.407985+00:00
-- url     : https://prove2.me/theorems/3bf8c338-1822-497f-93a4-0e3e6be73cc6
-- title:
--   Ellipsoid: coefficient linear errors
-- statement:
--   The Ellipsoid construction uses the coefficient linear errors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L139-L191
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L139-L191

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

theorem SoberonConvexBody.Ellipsoid.coefficient_linear_errors (e : E4 ≃ₗ[Real] E4) (t : E4) (beta : Real)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/800)
    (he : forall x, norm (e x-x) ≤ beta*norm x) (ht : norm t ≤ beta)
    (u : UnitSphere) :
    |coeffA e u-1+2*inner Real (u : E4) (e (u : E4)-(u : E4))| ≤ 8*beta^2 ∧
    |coeffB e t u-inner Real (u : E4) t| ≤ 6*beta^2 := by sorry
