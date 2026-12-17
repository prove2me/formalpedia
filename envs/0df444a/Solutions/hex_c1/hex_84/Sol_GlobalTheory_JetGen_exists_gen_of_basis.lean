-- Prove2me | solution 1 for GlobalTheory.JetGen.exists_gen_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:24:43.891207+00:00
-- url     : https://prove2.me/submissions/798c410a-3f9c-490c-9626-7b571e887b0e

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem solution {L L' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module B L'] {g : ℕ}
    (e : Module.Basis (Fin g) R L) (e' : Module.Basis (Fin g) B L') (φ : L →ₛₗ[algebraMap R B] L') (hφ : ∀ j, φ (e j) = e' j)
    (δ : L [⋀^Fin g]→ₗ[R] R) (hδ : Submodule.span R {δ} = ⊤) :
    ∃ δ' : L' [⋀^Fin g]→ₗ[B] B, Submodule.span B {δ'} = ⊤ ∧ ∀ v, δ' (fun j ↦ φ (v j)) = algebraMap R B (δ v) := by
  -- δ e is a unit
  have hdet : e.det ∈ Submodule.span R {δ} := by rw [hδ]; trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hdet
  have hu : IsUnit (δ e) := by
    have h1 : (r • δ) e = 1 := by rw [hr]; exact e.det_self
    refine IsUnit.of_mul_eq_one r ?_
    simpa [mul_comm] using h1
  have hδe : ∀ v : Fin g → L, δ v = δ e * e.det v := by
    intro v
    have := AlternatingMap.eq_smul_basis_det e δ
    conv_lhs => rw [this]
    rfl
  have hcomp : ∀ v : Fin g → L, e'.det (fun j => φ (v j)) = algebraMap R B (e.det v) := by
    intro v
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    have : φ (v j) = ∑ k, algebraMap R B (e.repr (v j) k) • e' k := by
      conv_lhs => rw [← e.sum_repr (v j)]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smulₛₗ, hφ]
    rw [this, Module.Basis.repr_sum_self]
  refine ⟨algebraMap R B (δ e) • e'.det, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (hu.map (algebraMap R B)).exists_right_inv
    rw [eq_top_iff]
    intro ω _
    have hω := AlternatingMap.eq_smul_basis_det e' ω
    have : ω = (ω e' * w) • (algebraMap R B (δ e) • e'.det) := by
      have h3 : ω e' * w * algebraMap R B (δ e) = ω e' := by
        rw [_root_.mul_assoc, _root_.mul_comm w, hw, _root_.mul_one]
      rw [smul_smul, h3]
      exact hω
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro v
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    rw [hcomp, hδe v, _root_.map_mul]
