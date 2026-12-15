-- Prove2me | solution 1 for ShorEBAdditivity.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:55:06.608203+00:00
-- url     : https://prove2.me/submissions/03aa806e-fc01-464c-8b0b-6434dc86904f

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_ce.hex_cb.Def_ShorEBAdditivity_IsEntanglementBreaking

open Matrix
open scoped Kronecker ComplexOrder

namespace ShorAux18

lemma dens_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : QAlgorithms.IsDensityMatrix M) :
    ∃ (l : ι → ℝ) (u : ι → EuclideanSpace ℂ ι), (∀ k, 0 ≤ l k) ∧ ∑ k, l k = 1 ∧
      (∀ k, ‖u k‖ = 1) ∧ M = ∑ k, (l k : ℂ) • QAlgorithms.pureDensity (u k) := by
  have hH := hM.1.1
  refine ⟨hH.eigenvalues, fun k => hH.eigenvectorBasis k, hM.1.eigenvalues_nonneg, ?_,
    fun k => hH.eigenvectorBasis.orthonormal.1 k, ?_⟩
  · have := hH.trace_eq_sum_eigenvalues
    rw [hM.2] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.one_re, Complex.re_sum] at h2
    rw [h2]; rfl
  · have hd : M = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ :=
      hH.spectral_theorem
    conv_lhs => rw [hd]
    ext x y
    simp only [mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.sum_apply, Matrix.smul_apply,
      QAlgorithms.pureDensity, Matrix.of_apply, smul_eq_mul,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RCLike.star_def]
    ring

lemma chan_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ψ : QAlgorithms.Superop ι κ) (hΨ : QAlgorithms.IsChannel Ψ) (X : Matrix ι ι ℂ) :
    (Ψ X).trace = X.trace := by
  obtain ⟨m, E, hK, hE⟩ := hΨ
  rw [hE, QAlgorithms.krausApply, Matrix.trace_sum]
  have : ∀ j, (E j * X * (E j)ᴴ).trace = ((E j)ᴴ * E j * X).trace := fun j => by
    rw [Matrix.trace_mul_cycle]
  simp_rw [this, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hK, Matrix.one_mul]

end ShorAux18

open ShorAux18 QAlgorithms ShorEBAdditivity in
theorem solution {A B B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] (Φ : Superop B B') (hΦ : IsChannel Φ)
    (hEB : IsEntanglementBreaking Φ) (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    ∃ (m : ℕ) (q : Fin m → ℝ) (a : Fin m → EuclideanSpace ℂ A)
      (b : Fin m → EuclideanSpace ℂ B'),
      (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ (∀ j, ‖a j‖ = 1) ∧ (∀ j, ‖b j‖ = 1) ∧
      idTensorSuperop Φ ρ = ∑ j, (q j : ℂ) • (pureDensity (a j) ⊗ₖ pureDensity (b j)) := by
  classical
  set e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  set f : Fin (Fintype.card A) × B → A × B := fun p => (e.symm p.1, p.2)
  set X : Matrix (Fin (Fintype.card A) × B) (Fin (Fintype.card A) × B) ℂ := ρ.submatrix f f
  have hX : IsDensityMatrix X := by
    refine ⟨hρ.1.submatrix f, ?_⟩
    rw [← hρ.2]
    simp only [X, Matrix.trace, Matrix.diag, submatrix_apply, Fintype.sum_prod_type, f]
    exact e.symm.sum_comp (fun a => ∑ b, ρ (a, b) (a, b))
  obtain ⟨n, w, Am, Bm, hw, hAB, hsep⟩ := hEB _ X hX
  set g : A × B' → Fin (Fintype.card A) × B' := fun p => (e p.1, p.2)
  set A2 : Fin n → Matrix A A ℂ := fun j => (Am j).submatrix e e
  have hA2 : ∀ j, IsDensityMatrix (A2 j) := fun j => by
    refine ⟨(hAB j).1.1.submatrix e, ?_⟩
    rw [← (hAB j).1.2]
    simp only [A2, Matrix.trace, Matrix.diag, submatrix_apply]
    exact e.sum_comp (fun a => Am j a a)
  have hmain : idTensorSuperop Φ ρ = ∑ j, (w j : ℂ) • (A2 j ⊗ₖ Bm j) := by
    have h1 : idTensorSuperop Φ ρ = (idTensorSuperop Φ X).submatrix g g := by
      ext p r
      simp [idTensorSuperop, X, f, g]
    rw [h1, hsep]
    ext p r
    simp [Matrix.sum_apply, A2, g]
  -- weights sum to one
  have hw1 : ∑ j, w j = 1 := by
    have ht : (idTensorSuperop Φ ρ).trace = 1 := by
      rw [← hρ.2]
      simp only [Matrix.trace, Matrix.diag, idTensorSuperop, Matrix.of_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := chan_trace Φ hΦ (Matrix.of fun i i' => ρ (a, i) (a, i'))
      simpa [Matrix.trace] using this
    rw [hmain, Matrix.trace_sum] at ht
    simp only [Matrix.trace_smul, Matrix.trace_kronecker, (hA2 _).2, (hAB _).2.2, mul_one,
      smul_eq_mul] at ht
    exact_mod_cast ht
  choose l u hl0 hl1 hu hdA using fun j => dens_decomp (A2 j) (hA2 j)
  choose l' v hl0' hl1' hv hdB using fun j => dens_decomp (Bm j) (hAB j).2
  set T := Fin n × A × B'
  set eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨Fintype.card T, fun t => w (eT.symm t).1 * l (eT.symm t).1 (eT.symm t).2.1 *
      l' (eT.symm t).1 (eT.symm t).2.2, fun t => u (eT.symm t).1 (eT.symm t).2.1,
      fun t => v (eT.symm t).1 (eT.symm t).2.2,
      fun t => mul_nonneg (mul_nonneg (hw _) (hl0 _ _)) (hl0' _ _), ?_, fun t => hu _ _,
      fun t => hv _ _, ?_⟩
  · rw [eT.symm.sum_comp (fun t : T => w t.1 * l t.1 t.2.1 * l' t.1 t.2.2)]
    simp only [T, Fintype.sum_prod_type]
    rw [← hw1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hl1, hl1', one_mul, mul_one]
  · rw [eT.symm.sum_comp (fun t : T => ((w t.1 * l t.1 t.2.1 * l' t.1 t.2.2 : ℝ) : ℂ) •
      (pureDensity (u t.1 t.2.1) ⊗ₖ pureDensity (v t.1 t.2.2)))]
    simp only [T, Fintype.sum_prod_type]
    rw [hmain]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdA j, hdB j]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by push_cast; ring
