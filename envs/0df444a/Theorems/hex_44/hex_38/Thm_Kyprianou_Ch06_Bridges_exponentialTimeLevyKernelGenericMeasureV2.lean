-- Prove2me | Theorems.hex_44.hex_38.Thm_Kyprianou_Ch06_Bridges_exponentialTimeLevyKernelGenericMeasureV2
-- name    : Kyprianou.Ch06.Bridges.exponentialTimeLevyKernelGenericMeasureV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:56:07.305069+00:00
-- url     : https://prove2.me/theorems/44385b74-f3a6-4d3a-baf0-a5b77c09a518
-- title:
--   Exponential-time Lévy kernel with full restricted integral transport
-- statement:
--   Use a common jointly measurable right-continuous version of the source process and the already proved truncated first-moment bound and fixed-level atomlessness. The generic exponential kernel transport gives the measure; the unrestricted characteristic exponent is the complex Frullani quotient. All restricted integrals transfer back by equality of the fixed-time sections.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.exponentialTimeLevyKernelGenericMeasureV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (p : Real)
    (psi : Real → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta)) :
    ∃ J : Measure (NNReal × Real),
      J {z | z.2 = 0} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) J) ∧
      (∀ v t : Real, Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂J) =
        (p : Complex) / ((p : Complex) - Complex.I * (v : Complex) + psi t)) ∧
      (∀ v t : Real, (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂J.restrict {z | 0 < z.2}) =
        (∫ r in Ioi (0 : Real), ∫ w,
          if 0 < X r.toNNReal w then
            (Complex.exp (Complex.I *
              (↑(v*r+t*X r.toNNReal w) : Complex)) - 1) *
                Complex.exp (↑(-p*r) : Complex) / (↑r : Complex)
          else 0 ∂P ∂volume)) ∧
      (∀ v t : Real, (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂J.restrict {z | z.2 < 0}) =
        (∫ r in Ioi (0 : Real), ∫ w,
          if X r.toNNReal w < 0 then
            (Complex.exp (Complex.I *
              (↑(v*r+t*X r.toNNReal w) : Complex)) - 1) *
                Complex.exp (↑(-p*r) : Complex) / (↑r : Complex)
          else 0 ∂P ∂volume)) ∧
      (∀ (f : NNReal × Real → Complex) (S : Set Real), Measurable f →
        MeasurableSet S → Integrable f (J.restrict {z | z.2 ∈ S}) →
        (∫ z in {z | z.2 ∈ S}, f z ∂J) =
          ∫ r in Ioi (0 : Real), ∫ w,
            {w | X r.toNNReal w ∈ S}.indicator (fun w =>
              f (r.toNNReal,X r.toNNReal w) *
                Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) w ∂P ∂volume) := by
  sorry
