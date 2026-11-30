-- Prove2me | Theorems.hex_11.hex_8b.Thm_Kyprianou_Ch05_finiteCountPerturbationNullRangeV1
-- name    : Kyprianou.Ch05.finiteCountPerturbationNullRangeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:35:29.071378+00:00
-- url     : https://prove2.me/theorems/118b99e2-6b30-50da-9c40-54736117b514
-- title:
--   Finite integer-count perturbation preserves null closed ranges
-- statement:
--   A bounded integer-valued perturbation shifts the original null closed range into a finite union of translated closed null sets. That union also contains the closure of the perturbed range.
-- source:
--   Bretagnolle (1971), Theorem 3; Poisson perturbation argument

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.finiteCountPerturbationNullRangeV1
    (f : ℝ≥0 → ℝ) (N : ℝ≥0 → ℕ) (x : ℝ)
    (T : ℝ≥0) (B : ℕ) (hB : ∀ t ∈ Icc 0 T, N t ≤ B)
    (hn : volume (closure (f '' Icc 0 T)) = 0) :
    volume (closure ((fun t => f t - x * (N t : ℝ)) '' Icc 0 T)) = 0 := by sorry
