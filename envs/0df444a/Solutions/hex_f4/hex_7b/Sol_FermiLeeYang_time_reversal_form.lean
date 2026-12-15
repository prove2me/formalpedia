-- Prove2me | solution 1 for FermiLeeYang.time_reversal_form
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:39:48.659912+00:00
-- url     : https://prove2.me/submissions/837a3a72-172a-4c17-8467-d7a2c037f81f

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang.TRF

lemma JtJ_apply {S : Type*} [Fintype S] [DecidableEq S]
    (t : Matrix (S × Fin 2) (S × Fin 2) ℂ) (i j : S) :
    ((timeRevJ S)ᵀ * t * timeRevJ S) (i, 0) (j, 0) = t (i, 1) (j, 1) ∧
    ((timeRevJ S)ᵀ * t * timeRevJ S) (i, 0) (j, 1) = -t (i, 1) (j, 0) ∧
    ((timeRevJ S)ᵀ * t * timeRevJ S) (i, 1) (j, 0) = -t (i, 0) (j, 1) ∧
    ((timeRevJ S)ᵀ * t * timeRevJ S) (i, 1) (j, 1) = t (i, 0) (j, 0) := by
  simp only [timeRevJ, Matrix.mul_apply, Matrix.transpose_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Fin.sum_univ_two]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq']

end FermiLeeYang.TRF

open FermiLeeYang FermiLeeYang.TRF in
theorem solution {S : Type*} [Fintype S] [DecidableEq S]
    (t : Matrix (S × Fin 2) (S × Fin 2) ℂ) (ht : t.IsHermitian) :
    (timeRevJ S)ᵀ * t * timeRevJ S = t.map star ↔
      ∃ C Dx Dy Dz : Matrix S S ℝ, Cᵀ = C ∧ Dxᵀ = -Dx ∧ Dyᵀ = -Dy ∧ Dzᵀ = -Dz ∧
        t = kroneckerMap (· * ·) (C.map (↑)) (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Complex.I • (kroneckerMap (· * ·) (Dx.map (↑)) FermiCap.Gaussian.pauliX +
            kroneckerMap (· * ·) (Dy.map (↑)) FermiCap.Gaussian.pauliY +
            kroneckerMap (· * ·) (Dz.map (↑)) FermiCap.Gaussian.pauliZ) := by
  have hh : ∀ x y, star (t y x) = t x y := fun x y => ht.apply x y
  constructor
  · intro h
    have he : ∀ x y, ((timeRevJ S)ᵀ * t * timeRevJ S) x y = star (t x y) := fun x y => by
      rw [h]; rfl
    refine ⟨Matrix.of fun i j => (t (i, 0) (j, 0)).re, Matrix.of fun i j => (t (i, 0) (j, 1)).im,
      Matrix.of fun i j => (t (i, 0) (j, 1)).re, Matrix.of fun i j => (t (i, 0) (j, 0)).im,
      ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      have := hh (j, 0) (i, 0)
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [← this]; simp
    · ext i j
      have h1 := hh (j, 0) (i, 1)
      have h2 := (JtJ_apply t i j).2.2.1
      rw [he] at h2
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
      rw [← h1]
      have := congrArg Complex.im h2
      simp at this ⊢
      linarith
    · ext i j
      have h1 := hh (j, 0) (i, 1)
      have h2 := (JtJ_apply t i j).2.2.1
      rw [he] at h2
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
      rw [← h1]
      have := congrArg Complex.re h2
      simp at this ⊢
      linarith
    · ext i j
      have := hh (j, 0) (i, 0)
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
      rw [← this]; simp
    · ext ⟨i, a⟩ ⟨j, b⟩
      obtain ⟨e00, e01, e10, e11⟩ := JtJ_apply t i j
      simp only [he] at e00 e01 e10 e11
      have r00 := congrArg Complex.re e00
      have i00 := congrArg Complex.im e00
      have r01 := congrArg Complex.re e01
      have i01 := congrArg Complex.im e01
      simp at r00 i00 r01 i01
      fin_cases a <;> fin_cases b <;>
        simp [kroneckerMap_apply, FermiCap.Gaussian.pauliX, FermiCap.Gaussian.pauliY,
          FermiCap.Gaussian.pauliZ] <;> apply Complex.ext <;> simp <;> linarith
  · rintro ⟨C, Dx, Dy, Dz, -, -, -, -, hT⟩
    ext ⟨i, a⟩ ⟨j, b⟩
    obtain ⟨e00, e01, e10, e11⟩ := JtJ_apply t i j
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      simp only [e00, e01, e10, e11, Matrix.map_apply] <;>
      rw [hT] <;>
      simp [kroneckerMap_apply, FermiCap.Gaussian.pauliX, FermiCap.Gaussian.pauliY,
        FermiCap.Gaussian.pauliZ] <;> apply Complex.ext <;> simp
