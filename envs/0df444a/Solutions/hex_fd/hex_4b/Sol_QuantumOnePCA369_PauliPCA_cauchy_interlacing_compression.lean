-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.cauchy_interlacing_compression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:20:18.284135+00:00
-- url     : https://prove2.me/submissions/9f93e395-0037-4e4a-a726-58586b0a1053

import Mathlib
import Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer
open Matrix
namespace QuantumOnePCA369.PauliPCA.CIaux
open QuantumOnePCA369.PauliPCA
theorem cauchy_interlacing {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (V : Matrix n m ℂ) (hV : Vᴴ * V = 1)
    (hVA : (Vᴴ * A * V).IsHermitian) (j : ℕ) (hjm : j < Fintype.card m) (hjn : j < Fintype.card n) :
    hVA.eigenvalues₀ ⟨j, hjm⟩ ≤ hA.eigenvalues₀ ⟨j, hjn⟩ := by
  obtain ⟨-, ⟨W, hWdim, hW⟩⟩ := hermitian_courant_fischer (Vᴴ * A * V) hVA ⟨j, hjm⟩
  obtain ⟨h1, -⟩ := hermitian_courant_fischer A hA ⟨j, hjn⟩
  have hinj : Function.Injective V.mulVecLin := by
    intro a b hab
    have := congrArg (fun y => Vᴴ *ᵥ y) hab
    simpa [mulVecLin_apply, mulVec_mulVec, hV] using this
  have hdim : Module.finrank ℂ (W.map V.mulVecLin) = j + 1 := by
    rw [← (Submodule.equivMapOfInjective _ hinj W).finrank_eq]; exact hWdim
  obtain ⟨y, hyW, hy0, hy⟩ := h1 (W.map V.mulVecLin) (by simp only; omega)
  obtain ⟨x, hxW, rfl⟩ := hyW
  have hx := hW x hxW
  have hq : (star (V *ᵥ x) ⬝ᵥ (A *ᵥ (V *ᵥ x))) = star x ⬝ᵥ ((Vᴴ * A * V) *ᵥ x) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hn : (star (V *ᵥ x) ⬝ᵥ (V *ᵥ x)) = star x ⬝ᵥ x := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec]
  simp only [mulVecLin_apply] at hy hy0
  rw [hq, hn] at hy
  have hpos : 0 < (star x ⬝ᵥ x).re := by
    have hx0 : x ≠ 0 := by rintro rfl; simp at hy0
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    have : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
      simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
    rw [this]
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
  nlinarith
end QuantumOnePCA369.PauliPCA.CIaux
open Matrix in
theorem solution :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (hA : A.IsHermitian) (V : Matrix n m ℂ), Vᴴ * V = 1 → ∀ (hVA : (Vᴴ * A * V).IsHermitian) (j : ℕ) (hjm : j < Fintype.card m) (hjn : j < Fintype.card n), hVA.eigenvalues₀ ⟨j, hjm⟩ ≤ hA.eigenvalues₀ ⟨j, hjn⟩ := by
  intro n m _ _ _ _ A hA V hV hVA j hjm hjn
  exact QuantumOnePCA369.PauliPCA.CIaux.cauchy_interlacing A hA V hV hVA j hjm hjn
