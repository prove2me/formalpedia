-- Prove2me | Theorems.hex_3c.hex_68.Thm_AlgebraicGeometry_Scheme_hasJacobianPointModel_of_smoothProperCurve
-- name    : AlgebraicGeometry.Scheme.hasJacobianPointModel_of_smoothProperCurve
-- status  : Open
-- author  : @tomasz
-- created : 2026-12-03T12:38:20.370332+00:00
-- url     : https://prove2.me/theorems/3c6891b3-1de2-5ea5-9c4d-67d9c6fa413d
-- title:
--   The Jacobian point model for a smooth proper curve
-- statement:
--   The degree-zero Picard groups of a smooth proper integral curve over algebraically closed extensions are the points of one proper integral commutative group scheme over the base field. Each Picard group is first étale cohomology of units, with the indicated surjective degree map.
-- source:
--   Stacks Project, Lemma 44.6.7 and Theorem 59.24.1, https://stacks.math.columbia.edu/tag/0BA0.

import Definitions.hex_4b.hex_ac.Def_AlgebraicGeometry_JacobianPointModel

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponKummerSequence (units)
universe u

theorem AlgebraicGeometry.Scheme.hasJacobianPointModel_of_smoothProperCurve
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r] (_ : topologicalKrullDim X = 1) :
    PhilipponJacobianPicardReduction.HasJacobianPointModel r := by sorry
