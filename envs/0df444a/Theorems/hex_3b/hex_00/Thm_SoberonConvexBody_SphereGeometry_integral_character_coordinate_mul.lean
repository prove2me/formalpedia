-- Prove2me | Theorems.hex_3b.hex_00.Thm_SoberonConvexBody_SphereGeometry_integral_character_coordinate_mul
-- name    : SoberonConvexBody.SphereGeometry.integral_character_coordinate_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:10:00.941338+00:00
-- url     : https://prove2.me/theorems/3b007dca-8e76-4f7f-a10c-6759892dd1ea
-- title:
--   Sphere Geometry: integral character coordinate mul
-- statement:
--   The Sphere Geometry construction uses the integral character coordinate mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L85-L121
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L85-L121

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.integral_character_coordinate_mul (I : Finset (Fin 4)) (hI : I.Nonempty)
    (k l : Fin 4) :
    (∫ u : UnitSphere,
      coordinateCharacter I u * ((u : V) k * (u : V) l) ∂sphereVolume) =
      if k ≠ l ∧ I = {k,l} then coordinateMoment {k,l} else 0 := by sorry
