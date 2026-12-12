-- Prove2me | Theorems.hex_2b.hex_ad.Thm_HKOT23_FiniteSampler_unitary_representation_operators
-- name    : HKOT23.FiniteSampler.unitary_representation_operators
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:29:27.066164+00:00
-- url     : https://prove2.me/theorems/2badb8ce-fade-54a9-a467-05d1877a5f7b
-- title:
--   Continuous isometric action from a matrix representation
-- statement:
--   Realize a continuous finite unitary representation as a continuous homomorphism into Euclidean operators with isometric action. Inverse elements act by adjoints.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix ContinuousLinearMap InnerProductSpace

theorem HKOT23.FiniteSampler.unitary_representation_operators {G I : Type*} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) :
    ∃ (T : G →* (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I))
      (U : G → EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ I),
      Continuous T ∧
      (∀ g, T g = Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (ρ g).val ∧ (U g).toContinuousLinearMap = T g) ∧
      ∀ g x y, inner ℂ (T g x) y = inner ℂ x (T g⁻¹ y) := by sorry
