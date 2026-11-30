-- Prove2me | Theorems.hex_43.hex_06.Thm_SoberonConvexBody_SphereGeometry_quadratic_selection
-- name    : SoberonConvexBody.SphereGeometry.quadratic_selection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:09:14.40511+00:00
-- url     : https://prove2.me/theorems/4306585b-aca2-5eb4-9adb-451d45c87468
-- title:
--   Sphere Geometry: quadratic selection
-- statement:
--   The Sphere Geometry construction uses the quadratic selection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L46-L52
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L46-L52

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.quadratic_selection (I : Finset (Fin 4)) (hI : I.Nonempty) (k l : Fin 4) :
    (∑ s : SignQuad, cubeCharacter I s *
      signFactor (quadPattern s k) * signFactor (quadPattern s l)) =
      if k ≠ l ∧ I = {k,l} then (16 : Real) else 0 := by sorry
