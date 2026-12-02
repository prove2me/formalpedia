-- Prove2me | Theorems.hex_02.hex_f5.Thm_AlgebraicGeometry_Scheme_subsingleton_etale_units_H_succ_succ_of_smoothProperCurve
-- name    : AlgebraicGeometry.Scheme.subsingleton_etale_units_H_succ_succ_of_smoothProperCurve
-- status  : Proved
-- author  : @tomasz
-- created : 2026-11-29T07:03:23.970363+00:00
-- url     : https://prove2.me/theorems/02f50177-f6a2-504e-92cd-f4fa8344eba4
-- title:
--   Higher étale cohomology of units on a smooth proper curve
-- statement:
--   The small étale cohomology groups of the sheaf of units on a smooth proper integral curve over an algebraically closed field vanish in degrees at least two.
-- source:
--   Stacks Project, Theorem 59.68.5, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponKummerSequence (units)
universe u

theorem AlgebraicGeometry.Scheme.subsingleton_etale_units_H_succ_succ_of_smoothProperCurve
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r] (_ : topologicalKrullDim X = 1) (q : ℕ) :
    Subsingleton ((units X).H (q + 2)) := by sorry
