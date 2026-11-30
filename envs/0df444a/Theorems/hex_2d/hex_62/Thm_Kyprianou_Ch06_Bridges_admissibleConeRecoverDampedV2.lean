-- Prove2me | Theorems.hex_2d.hex_62.Thm_Kyprianou_Ch06_Bridges_admissibleConeRecoverDampedV2
-- name    : Kyprianou.Ch06.Bridges.admissibleConeRecoverDampedV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:40:48.877339+00:00
-- url     : https://prove2.me/theorems/2d62998e-2999-5916-961d-b7882091be22
-- title:
--   Recover the signed finite-variation Lévy representation from the compact directional limit
-- statement:
--   Restrict the compact measure to the origin corner and its complement. Integrate the directional coordinate on the corner to obtain both drift coefficients. On the complement divide by the sum of the exponential deficits and map through negative logarithms. The truncated first moment is bounded by twice the total compact mass. The continuous divided-difference identity then gives the damped transform.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Measure.FiniteMeasure
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.admissibleConeRecoverDampedV2 (positive : Bool) (mu : Measure (NNReal × Real))
    [IsProbabilityMeasure mu]
    (lam : FiniteMeasure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1))
    (hgraph : ∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
      (q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real)) = 1-(q.1 : Real))
    (hpos : ∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
      0 < (q.1 : Real) ∧ 0 < (q.2.1 : Real))
    (htransform : ∀ (a b : Complex) (P Q G H : C(Set.Icc (0 : Real) 1,Complex)),
        (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) →
        (∀ x, Q x - 1 = (↑(1-(x : Real)) : Complex)*H x) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → P x = Complex.exp (-a*(t : Complex))) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → Q x = Complex.exp (-b*(t : Complex))) →
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (∫ q, (↑(q.2.2 : Real) : Complex)*G q.1 +
            (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1 ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)))) :
    ∃ (d b : Real) (J : Measure (NNReal × Real)),
      0 ≤ d ∧ 0 ≤ b ∧ J {(0,0)} = 0 ∧
      J {z | if positive then z.2 < 0 else 0 < z.2} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      ∀ (a c : Complex), 0 < a.re → 0 < c.re →
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (-a*(d : Complex)-c*(b : Complex) +
            ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J) := by
  sorry
