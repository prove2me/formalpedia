-- Prove2me | Theorems.hex_3c.hex_6b.Thm_Kyprianou_Ch06_Bridges_exponentialTimeLevyKernelMeasureV2
-- name    : Kyprianou.Ch06.Bridges.exponentialTimeLevyKernelMeasureV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:35:47.776501+00:00
-- url     : https://prove2.me/theorems/3c6bb9a5-e71b-5dd1-8879-771f5b1ac61c
-- title:
--   Joint exponential-time Lévy measure with signed kernel integrals
-- statement:
--   Construct the pushforward of the positive-time product measure weighted by exp(-pt)/t using a jointly measurable modification of the cadlag process. Establish finite-variation integrability from small-time truncated first-moment bounds. Non-compound-Poisson implies zero spatial axis mass via almost-every-time atomlessness. Apply complex Frullani to the unrestricted exponent and Fubini to each signed restriction.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.exponentialTimeLevyKernelMeasureV2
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
          else 0 ∂P ∂volume)) := by
  sorry
