-- Prove2me | Theorems.hex_29.hex_c9.Thm_Kyprianou_Ch04_exercise45UniformJumpLimitV1
-- name    : Kyprianou.Ch04.exercise45UniformJumpLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:56:24.719064+00:00
-- url     : https://prove2.me/theorems/29c9ebb9-0f1b-4f70-91cf-e0a5182291b7
-- title:
--   Uniform cutoff convergence implies convergence of actual jumps
-- statement:
--   Uniform cutoff convergence implies convergence of actual jumps
-- source:
--   Kyprianou Chapter 2 and Exercise 4.5 canonical jump reconstruction

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Uniform approximation on a compact interval preserves the limit of jump sizes. -/
theorem Kyprianou.Ch04.exercise45UniformJumpLimitV1 (F : ℕ → NNReal → ℝ) (f : NNReal → ℝ)
    (T t : NNReal) (ht : 0 < t) (htT : t ≤ T) (L : ℕ → ℝ) (l : ℝ)
    (hF : ∀ n, Tendsto (F n) (nhdsWithin t (Iio t)) (nhds (L n)))
    (hf : Tendsto f (nhdsWithin t (Iio t)) (nhds l))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ s : NNReal, s ≤ T → |F n s - f s| < δ) :
    Tendsto (fun n => F n t - L n) atTop (nhds (f t - l)) := by
  sorry
