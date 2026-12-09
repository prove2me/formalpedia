-- Prove2me | Theorems.hex_48.hex_77.Thm_HKOT23_FiniteSampler_dense_finite_embedded_generators
-- name    : HKOT23.FiniteSampler.dense_finite_embedded_generators
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:21:46.785213+00:00
-- url     : https://prove2.me/theorems/4877573d-09a3-5825-bedc-4b51bbbd6a0f
-- title:
--   Finite inverse-closed dense generators from embedded two-gate sets
-- statement:
--   Given an inverse-closed extension of a dense two-generator subgroup and finitely many continuous embeddings that generate the ambient group, the finite images generate a dense subgroup.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

open Classical in
theorem HKOT23.FiniteSampler.dense_finite_embedded_generators {E K G : Type*} [Fintype E] [Group K] [TopologicalSpace K]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DecidableEq G]
    (R P : K) (denseKP : Dense ((Subgroup.closure ({R,P} : Set K) : Subgroup K) : Set K))
    (embed : E → K →* G) (hcont : ∀ i, Continuous (embed i))
    (hGenerate : ∀ H : Subgroup G, (∀ i x, embed i x ∈ H) → H = ⊤) :
    ∃ S : Finset G, (∀ x ∈ S, x⁻¹ ∈ S) ∧
      (∀ x ∈ S, ∃ i, x = embed i R ∨ x = embed i P ∨ x = embed i R⁻¹ ∨ x = embed i P⁻¹) ∧
      Dense ((Subgroup.closure (S : Set G) : Subgroup G) : Set G) := by sorry
