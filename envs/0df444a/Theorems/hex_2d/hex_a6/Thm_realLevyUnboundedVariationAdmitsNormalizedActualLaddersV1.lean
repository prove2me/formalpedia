-- Prove2me | Theorems.hex_2d.hex_a6.Thm_realLevyUnboundedVariationAdmitsNormalizedActualLaddersV1
-- name    : realLevyUnboundedVariationAdmitsNormalizedActualLaddersV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-04T07:21:58.884354+00:00
-- url     : https://prove2.me/theorems/2da655b4-4463-5115-bb67-5de3d3040925
-- title:
--   Actual normalized ascending and descending ladders for an unbounded-variation Lévy process
-- statement:
--   A non-compound real Lévy process of unbounded variation on a complete probability space admits actual ascending and descending maximum local times on the same completed natural filtration, together with their killed joint Laplace exponents. The clocks can be normalized so that the characteristic exponent is exactly the product of the two signed characteristic boundary factors, the temporal Laplace factors multiply to q at every positive rate q, and the two logs of the rate-one inverse-clock discounts at unit clock level multiply to one.
-- source:
--   Kyprianou (2006), Chapter 6 equation (6.21), p. 159, and the unit normalization after (7.13), p. 194, used for Chapter 7.

import Theorems.hex_d7.hex_ec.Thm_realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
import Theorems.hex_c0.hex_b6.Thm_regularAdmissibleClockPositiveRescaleActualLawV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_a4.hex_da.Thm_Kyprianou_Ch06_wienerHopfSignedFrullaniAndNormalisationV2
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_e8.hex_63.Thm_completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem realLevyUnboundedVariationAdmitsNormalizedActualLaddersV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 ν)
    (hUV : ¬ (sigma2 = 0 ∧ (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂ν) < ⊤))
    (Ψ : ℝ → ℂ)
    (hΨ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * Ψ θ)) :
    ∃ (F : Filtration NNReal m) (Lu Ld : NNReal → Ω → NNReal) (ku kd : ℂ → ℂ → ℂ),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X Lu ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) (fun t w => -X t w) Ld ∧
      (∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A) ∧
      (∀ t : NNReal, Measurable[F t] (X t)) ∧
      (∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
        (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
        P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
          P B * P {w | ∀ i, X (times i) w ∈ A i}) ∧
      (∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime Lu r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a * (↑((t.untopD 0:NNReal):ℝ):ℂ) +
            z * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
          Complex.exp (-(↑(r:ℝ):ℂ)*ku a z)) ∧
      (∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime Ld r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a * (↑((t.untopD 0:NNReal):ℝ):ℂ) +
            z * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w):ℂ))) ∂P) =
          Complex.exp (-(↑(r:ℝ):ℂ)*kd a z)) ∧
      (∀ θ : ℝ, ku 0 (-Complex.I*(θ:ℂ)) * kd 0 (Complex.I*(θ:ℂ)) = Ψ θ) ∧
      (∀ q : ℝ, 0 < q → ku (q:ℂ) 0 * kd (q:ℂ) 0 = (q:ℂ)) ∧
      Real.log (∫ w, let t := inverseLocalTime Lu 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ld 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) = 1 := by
  sorry
