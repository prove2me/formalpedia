-- Prove2me | Theorems.hex_09.hex_48.Thm_Kyprianou_Ch08_StageB_stable_one_sided_overshoot_beta_prime
-- name    : Kyprianou.Ch08.StageB.stable_one_sided_overshoot_beta_prime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:47:36.017358+00:00
-- url     : https://prove2.me/theorems/09486d43-f6ec-5271-beea-be8e826f99be
-- title:
--   One-sided downward overshoot for a spectrally negative stable law
-- statement:
--   For a stable real Levy process with Laplace exponent beta to the power alpha, 1 < alpha < 2, the finite downward overshoot from positive a has the beta-prime CDF indexed by alpha minus one at y/a. The stopping position and strict clock are the actual process observables.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch07 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.stable_one_sided_overshoot_beta_prime {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (ψ : ℝ → ℂ)
    (hΨ : ∀ (t : ℝ≥0) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * ψ θ))
    (α : ℝ) (hα : 1 < α ∧ α < 2)
    (hStable : ∀ (t : ℝ≥0) (β : ℝ), 0 ≤ β →
      (∫ w, Real.exp (β * X t w) ∂P) = Real.exp ((t : ℝ) * β ^ α))
    (a y : ℝ) (ha : 0 < a) (hy : 0 ≤ y)
    (hT : Measurable (firstEntranceTime (fun t w => -X t w) 0 (Ioi a)))
    (hY : Measurable (fun w =>
      -X ((firstEntranceTime (fun t w => -X t w) 0 (Ioi a) w).untopD 0) w)) :
    let T := tauMinus (shifted X a) 0
    (P {w | T w ≠ ⊤ ∧ -(a + X ((T w).untopD 0) w) ≤ y}).toReal =
      stableOvershootCDF α (y/a) := by sorry
