-- Prove2me | Theorems.hex_33.hex_7c.Thm_OAI_PiExponent_FormalInterpolation_curve_bound_bounded_power_system_origin_support_geometry_20261023_11
-- name    : OAI.PiExponent.FormalInterpolation.curve_bound_bounded_power_system_origin_support_geometry_20261023_11
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-23T17:30:26.412281+00:00
-- url     : https://prove2.me/theorems/337ce0d9-a69c-417a-adf7-14faf7a86e6d
-- title:
--   Curve contact yields bounded sections whose weighted components vanish only at the origin
-- statement:
--   Construct a positive ordinary power I^s and a finite family in it with support degrees bounded by D < s (rho + eps), such that the common zero locus of the family’s degree-D weighted components lies in the origin. This isolates the geometric interpolation and ordinary-power section construction from the Nullstellensatz step. The quantitative bound and ordinary-power requirement are essential parts of the claim.
-- source:
--   openai/math Ampleness stack: WeightedIdealCurveBound implies eps-ample exceptional twist, hence Serre vanishing and eventual generation of I^n by weight ≤ n(rho+eps) sections.

import Definitions.hex_14.hex_88.Def_OAI_PiExponent_WeightedIdealCurveCriterion
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

open scoped BigOperators
open OAI.PiExponent.FormalInterpolation

theorem OAI.PiExponent.FormalInterpolation.curve_bound_bounded_power_system_origin_support_geometry_20261023_11
    {d : Nat} (I : Ideal (MvPolynomial (Fin d) Complex))
    (hfinite : Module.Finite Complex (MvPolynomial (Fin d) Complex ⧸ I))
    (w : Fin d → Rat) (hw : ∀ i, 0 < (w i : Real))
    (rho : Rat) (hrho : 0 ≤ rho)
    (hcurve : WeightedIdealCurveBound I w rho)
    (eps : Real) (heps : 0 < eps) :
    ∃ s : Nat, 0 < s ∧ ∃ D : Nat,
      (D : Real) < (s : Real) * ((rho : Real) + eps) ∧ 0 < D ∧
      ∃ m : Nat, ∃ g : Fin m → MvPolynomial (Fin d) Complex,
        (∀ j, g j ∈ I ^ s) ∧
        (∀ j, ∀ a ∈ (g j).support,
          ∑ k, (w k : Real) * (a k : Real) ≤ (D : Real)) ∧
        (∀ (x : Fin d → Complex),
          (∀ (j : Fin m), MvPolynomial.eval x
            (MvPolynomial.weightedHomogeneousComponent
              (fun k => (w k : ℚ)) (D : ℚ) (g j)) = 0) →
          ∀ (i : Fin d), x i = 0) := by sorry
