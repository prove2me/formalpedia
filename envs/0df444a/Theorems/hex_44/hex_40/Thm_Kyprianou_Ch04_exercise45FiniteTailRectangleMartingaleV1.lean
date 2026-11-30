-- Prove2me | Theorems.hex_44.hex_40.Thm_Kyprianou_Ch04_exercise45FiniteTailRectangleMartingaleV1
-- name    : Kyprianou.Ch04.exercise45FiniteTailRectangleMartingaleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:11:29.451591+00:00
-- url     : https://prove2.me/theorems/44409eca-78ee-4a82-90b1-6990a46cd50b
-- title:
--   exercise45FiniteTailRectangleMartingaleV1
-- statement:
--   Sort the finite cutoff and time grids. The anchored compensated Poisson integral is a martingale in each coordinate with respect to the corresponding local evaluation filtration; its terminal energy is bounded by the small-mark quadratic tail.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45FiniteTailRectangleMartingaleV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal)
      (r : ℕ → ℝ) (s : ℕ → NNReal) (n : ℕ),
      (∀ i, 0 < r i ∧ r i < b) → (∀ j, s j ≤ T) →
      ∃ (F G : Filtration ℕ inferInstance) (M : ℕ → ℕ → Ω → ℝ) (k l : ℕ),
        (∀ i ≤ k, Martingale (M i) F P) ∧
        Martingale (fun i => M i l) G P ∧
        (∀ᵐ w ∂P, ∀ i ≤ n, ∀ j ≤ n, ∃ u ≤ k, ∃ v ≤ l,
          A (r i) (s j) w-A b (s j) w = M u v w) ∧
        (∫⁻ w, (‖M k l w‖₊ : ENNReal)^2 ∂P) ≤
          ENNReal.ofReal ((T : ℝ) *
            (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal) := by
  sorry
