-- Prove2me | Theorems.hex_12.hex_54.Thm_Kyprianou_Ch04_rectangularMartingaleProbabilityV1
-- name    : Kyprianou.Ch04.rectangularMartingaleProbabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:11:16.583253+00:00
-- url     : https://prove2.me/theorems/1254092c-91b4-4c26-8ae6-76f0801e347f
-- title:
--   rectangularMartingaleProbabilityV1
-- statement:
--   Two-stage Doob and Markov bound the probability of a large value on a finite rectangular martingale grid.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch04.rectangularMartingaleProbabilityV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : Filtration ℕ inferInstance) (M : ℕ → ℕ → Ω → ℝ) (n m : ℕ)
    (hF : ∀ j ≤ n, Martingale (M j) F P) (hG : Martingale (fun j => M j m) G P)
    (δ : ℝ) (hδ : 0 < δ) :
    P {w | ∃ j ≤ n, ∃ i ≤ m, δ ≤ |M j i w|} ≤
      (16 * ∫⁻ w, (‖M n m w‖₊ : ENNReal)^2 ∂P) / ENNReal.ofReal (δ^2) := by
  sorry
