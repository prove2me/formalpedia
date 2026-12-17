-- Prove2me | solution 1 for GlobalTheory.LieDual.exists_lift_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:50:44.335006+00:00
-- url     : https://prove2.me/submissions/89ae7e1f-8971-42d7-8410-2a6efc0b25eb

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open scoped CategoryTheory.Obj

theorem solution {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
    (hσ : Function.Surjective (algebraMap R K)) {L L' : Type} {F F' : Type 1} [AddCommGroup L]
    [Module R L] [AddCommGroup L'] [Module K L'] [AddCommGroup F] [Module R F] [AddCommGroup F']
    [Module K F'] (l : L →ₗ[R] Module.Dual R F) (l' : L' →ₗ[K] Module.Dual K F') (p : F → F')
    {n : ℕ} (b : Module.Basis (Fin n) K L')
    (h : ∀ i, ∃ u : K, u ≠ 0 ∧ ∃ v, ∀ f, l' (u • b i) (p f) = algebraMap R K (l v f)) (z : L') :
    ∃ v, ∀ f, l' z (p f) = algebraMap R K (l v f) := by
  classical
  choose u hu v hv using h
  have hr : ∀ i, ∃ r : R, algebraMap R K r = b.repr z i * (u i)⁻¹ := fun i => hσ _
  choose r hr using hr
  refine ⟨∑ i, r i • v i, fun f => ?_⟩
  have hz : l' z = ∑ i, b.repr z i • l' (b i) := by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_smul l' _ _)
  have h1 : l' z (p f) = ∑ i, b.repr z i * l' (b i) (p f) := by
    rw [hz, LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [LinearMap.smul_apply, smul_eq_mul])
  have h2 : ∀ i, l' (b i) (p f) = (u i)⁻¹ * l' (u i • b i) (p f) := by
    intro i
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hu i), one_mul]
  have h3 : ∀ i, b.repr z i * l' (b i) (p f) = algebraMap R K (r i * l (v i) f) := by
    intro i
    rw [h2, ← mul_assoc, mul_comm (b.repr z i) , map_mul, hr i, hv i f]
    ring
  rw [h1, Finset.sum_congr rfl (fun i _ => h3 i), ← map_sum]
  congr 1
  simp [map_sum, LinearMap.sum_apply]
