-- Prove2me | solution 1 for SupplyCorr.theorem_1_weak_axiom
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:00.836976+00:00
-- url     : https://prove2.me/submissions/7199137c-c2d2-46e6-862a-1088a709d4e2

import Mathlib
import Definitions.hex_0a.hex_da.Def_SupplyCorr_Model

open Matrix SupplyCorr Filter Topology

theorem solution {N : ℕ} (y : (Fin N → ℝ) → Set (Fin N → ℝ))
    (hsup : LawOfSupply y) (hhom : IsHomogeneousZero y) :
    ∀ (p p' z z' : Fin N → ℝ), z ∈ y p → z' ∈ y p' → p ⬝ᵥ z' ≤ p ⬝ᵥ z := by
  intro p p' z z' hz hz'
  rw [← sub_nonneg, ← dotProduct_sub]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun t : ℝ => t * (p' ⬝ᵥ (z - z'))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (p' ⬝ᵥ (z - z'))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t htpos
  have hz't : z' ∈ y (t • p') := by rwa [hhom p' t htpos]
  have h := hsup p (t • p') z z' hz hz't
  rwa [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_nonneg] at h
