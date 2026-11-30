-- Prove2me | Theorems.hex_24.hex_d8.Thm_Kyprianou_Ch04_exercise45CountableTailCoverV1
-- name    : Kyprianou.Ch04.exercise45CountableTailCoverV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:07:53.529787+00:00
-- url     : https://prove2.me/theorems/24d82087-d746-58d4-a0f7-bb0ac2550db7
-- title:
--   exercise45CountableTailCoverV1
-- statement:
--   Countable cutoff and time grids capture every large tail oscillation, with a smaller threshold, using right continuity and the triangle inequality.
-- source:
--   Kyprianou (2006), Exercise 4.5, real cutoff Cauchy estimate

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45CountableTailCoverV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal) (δ : ℝ), 0 < δ →
      ∃ (r : ℕ → ℝ) (s : ℕ → NNReal),
      (∀ i, 0 < r i ∧ r i < b) ∧ (∀ j, s j ≤ T) ∧
      (∀ᵐ w ∂P, (∃ a q : ℝ, 0 < a ∧ a < b ∧ 0 < q ∧ q < b ∧
        ∃ t ≤ T, δ ≤ |A a t w-A q t w|) →
        ∃ i j : ℕ, δ/4 ≤ |A (r i) (s j) w-A b (s j) w|) := by
  sorry
