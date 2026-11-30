-- Prove2me | Theorems.hex_32.hex_2b.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere_pair
-- name    : SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:45.987062+00:00
-- url     : https://prove2.me/theorems/322b2429-6464-5f11-ac8a-f085b7da17fb
-- title:
--   Sphere Geometry: integral character quadratic Sphere pair
-- statement:
--   The Sphere Geometry construction uses the integral character quadratic Sphere pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L235-L249
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L235-L249

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere_pair
    (k l : Fin 4) (hkl : k ≠ l) (a : Real) (b : Fin 4 -> Real)
    (m : Fin 4 -> Fin 4 -> Real) :
    (∫ u : UnitSphere, coordinateCharacter {k,l} u * quadraticSphere a b m u
      ∂sphereVolume) = (m k l + m l k) * coordinateMoment {k,l} := by sorry
