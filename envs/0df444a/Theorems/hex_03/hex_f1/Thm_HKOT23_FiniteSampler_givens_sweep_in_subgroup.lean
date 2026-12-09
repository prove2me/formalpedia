-- Prove2me | Theorems.hex_03.hex_f1.Thm_HKOT23_FiniteSampler_givens_sweep_in_subgroup
-- name    : HKOT23.FiniteSampler.givens_sweep_in_subgroup
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:17:24.652114+00:00
-- url     : https://prove2.me/theorems/03f1e99d-54b9-5d21-8afb-de3637e23c24
-- title:
--   First-column clearing by a sweep of two-coordinate rotations
-- statement:
--   If a subgroup contains rotations for every pair involving a fixed pivot coordinate, it can clear all other entries of a vector and make the pivot amplitude nonnegative real.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
open Matrix

open Classical in
theorem HKOT23.FiniteSampler.givens_sweep_in_subgroup {I : Type*} [Fintype I] [DecidableEq I]
    (H : Subgroup (Matrix.specialUnitaryGroup I ℂ)) (pivot : I)
    (rot : ∀ (j : I), j ≠ pivot → ∀ v : I → ℂ,
      ∃ U : Matrix.specialUnitaryGroup I ℂ, U ∈ H ∧
        (U.val *ᵥ v) j = 0 ∧
        (∃ r : ℝ, 0 ≤ r ∧ (U.val *ᵥ v) pivot = r) ∧
        ∀ k, k ≠ pivot → k ≠ j → (U.val *ᵥ v) k = v k)
    (v : I → ℂ) :
    ∃ U : Matrix.specialUnitaryGroup I ℂ, U ∈ H ∧
      (∀ j, j ≠ pivot → (U.val *ᵥ v) j = 0) ∧
      ((∃ j, j ≠ pivot) → ∃ r : ℝ, 0 ≤ r ∧ (U.val *ᵥ v) pivot = r) := by sorry
