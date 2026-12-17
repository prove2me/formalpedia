-- Prove2me | solution 1 for GlobalTheory.ThetaIsoGood.map_eq_top_of_irr
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:50:41.662079+00:00
-- url     : https://prove2.me/submissions/8664a00d-f60e-4581-9f72-38bb02c8fdf0

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open Matrix Filter Topology

theorem solution {U V H : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [Group H]
    (S : Submodule ℂ U) (j : V →ₗ[ℂ] (H → ℂ)) (hj : Function.Injective j) (I : Submodule ℂ (H → ℂ))
    (hr : LinearMap.range j = I)
    (hI : ∀ N : Submodule ℂ (H → ℂ), N ≤ I → (∀ f ∈ N, ∀ x, (fun h => f (h * x)) ∈ N) → N = ⊥ ∨ N = I)
    (p : U →ₗ[ℂ] V) (heq : ∀ φ ∈ S, ∀ x, ∃ φ₁ ∈ S, j (p φ₁) = fun h => j (p φ) (h * x))
    (hne : ∃ φ ∈ S, p φ ≠ 0) : S.map p = ⊤ := by
  set N : Submodule ℂ (H → ℂ) := (S.map p).map j with hN
  have hle : N ≤ I := by
    rintro f hf
    obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hf
    rw [← hr]; exact LinearMap.mem_range_self j v
  have hinv : ∀ f ∈ N, ∀ x, (fun h => f (h * x)) ∈ N := by
    intro f hf x
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨φ₁, hφ₁, h⟩ := heq φ hφ x
    rw [← h]
    exact Submodule.mem_map.mpr ⟨p φ₁, Submodule.mem_map.mpr ⟨φ₁, hφ₁, rfl⟩, rfl⟩
  have hNI : N = ⊥ ∨ N = I := hI N hle hinv
  have hnb : N ≠ ⊥ := by
    obtain ⟨φ, hφ, hp⟩ := hne
    intro hb
    have hmem : j (p φ) ∈ N := Submodule.mem_map.mpr ⟨p φ, Submodule.mem_map.mpr ⟨φ, hφ, rfl⟩, rfl⟩
    rw [hb, Submodule.mem_bot] at hmem
    exact hp (hj (by rw [hmem, map_zero]))
  have hNeq : N = I := hNI.resolve_left hnb
  rw [eq_top_iff]
  intro v _
  have hv : j v ∈ N := by
    rw [hNeq, ← hr]; exact LinearMap.mem_range_self j v
  obtain ⟨w, hw, hjw⟩ := Submodule.mem_map.mp hv
  have : w = v := hj hjw
  rw [← this]; exact hw
