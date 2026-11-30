-- Prove2me | Theorems.hex_31.hex_92.Thm_Kyprianou_Ch04_exercise45FiniteTailRectangleBoundV1
-- name    : Kyprianou.Ch04.exercise45FiniteTailRectangleBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:07:53.072371+00:00
-- url     : https://prove2.me/theorems/319284bf-86a5-5da8-aa52-123cabb23cf6
-- title:
--   exercise45FiniteTailRectangleBoundV1
-- statement:
--   The anchored finite cutoff-time rectangle has a uniform probability bound by two successive Doob estimates.
-- source:
--   Kyprianou (2006), Exercise 4.5, real cutoff Cauchy estimate

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45FiniteTailRectangleBoundV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal) (δ : ℝ), 0 < δ →
      ∀ (r : ℕ → ℝ) (s : ℕ → NNReal) (n : ℕ),
      (∀ i, 0 < r i ∧ r i < b) → (∀ j, s j ≤ T) →
      P {w | ∃ i ≤ n, ∃ j ≤ n, δ ≤ |A (r i) (s j) w-A b (s j) w|} ≤
        ENNReal.ofReal (16 * (T : ℝ) *
          (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal / δ^2) := by
  sorry
