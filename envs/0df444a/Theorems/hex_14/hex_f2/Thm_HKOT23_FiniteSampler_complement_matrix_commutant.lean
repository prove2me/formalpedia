-- Prove2me | Theorems.hex_14.hex_f2.Thm_HKOT23_FiniteSampler_complement_matrix_commutant
-- name    : HKOT23.FiniteSampler.complement_matrix_commutant
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:02.923131+00:00
-- url     : https://prove2.me/theorems/14f2a206-6575-5749-a97b-4863979149fc
-- title:
--   Operators commuting with a full complementary matrix algebra
-- statement:
--   A matrix on a product basis commuting with every identity-tensored complementary matrix acts as an identity on the complement.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
open Matrix
open scoped Kronecker

open Classical in
theorem HKOT23.FiniteSampler.complement_matrix_commutant {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (j₀ : J) (M : Matrix (I × J) (I × J) ℂ)
    (comm : ∀ F : Matrix J J ℂ, M * ((1 : Matrix I I ℂ) ⊗ₖ F) =
      ((1 : Matrix I I ℂ) ⊗ₖ F) * M) :
    M = (Matrix.of (fun i j => M (i,j₀) (j,j₀))) ⊗ₖ (1 : Matrix J J ℂ) := by sorry
