-- Prove2me | solution 1 for GlobalTheory.PolExists.mem_of_annihilates
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:44:39.530396+00:00
-- url     : https://prove2.me/submissions/c82a68b2-1135-48f1-819b-a1896b9fe1b1

import Mathlib

noncomputable section
open NumberField
open AlgebraicGeometry CategoryTheory

theorem solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : LinearMap.BilinForm K V) [hψ : ψ.IsPerfPair] (F : Submodule K V)
    (hiso : ∀ f ∈ F, ∀ g ∈ F, ψ f g = 0) (hdim : 2 * Module.finrank K F = Module.finrank K V) (f : V)
    (hf : ∀ g ∈ F, ψ f g = 0) : f ∈ F := by
  let Φ : V →ₗ[K] Module.Dual K F := F.subtype.dualMap ∘ₗ ψ
  have hsurj : Function.Surjective Φ :=
    (LinearMap.dualMap_surjective_of_injective F.injective_subtype).comp hψ.bijective_left.2
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, finrank_top, Subspace.dual_finrank_eq] at hrk
  have hle : F ≤ LinearMap.ker Φ := fun x hx => by
    ext g; simp [Φ, hiso x hx g g.2]
  have heq : F = LinearMap.ker Φ := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [heq]
  ext g; simp [Φ, hf g g.2]
