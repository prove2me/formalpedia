-- Prove2me | Theorems.hex_16.hex_01.Thm_actualRegularInverseLadderBivariateExponentOnAnySpaceV1
-- name    : actualRegularInverseLadderBivariateExponentOnAnySpaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:01:16.104191+00:00
-- url     : https://prove2.me/theorems/1601cd62-fe65-5e19-b08e-6d36848ed1b9
-- title:
--   Actual bivariate ladder exponent for an arbitrary regular clock
-- statement:
--   On any probability space, the inverse of an admissible local-time clock at a regular maximum has a bivariate complex Laplace exponent. The exponent is continuous on the closed right half-plane product and differentiable in the height variable on its open right half-plane. Canonical clock comparison and completion are internal to the proof.
-- source:
--   Kyprianou Chapter 7 Theorem 7.7

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_46.hex_f8.Thm_continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_1b.hex_8b.Thm_actualLadderExponentTransportUnderClockScaleV1
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualRegularInverseLadderBivariateExponentOnAnySpaceV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hRegular : IsRegularFor P X 0 (Ici 0))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by sorry
