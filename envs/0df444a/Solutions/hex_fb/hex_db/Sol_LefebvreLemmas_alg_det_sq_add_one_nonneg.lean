-- Prove2me | solution 1 for LefebvreLemmas.alg_det_sq_add_one_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:40:39.659832+00:00
-- url     : https://prove2.me/submissions/6bf56b5c-f876-40b5-bea8-d03b62a0c812

import Mathlib

set_option autoImplicit false

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    0 ≤ (A * A + 1).det := by
  let f : ℝ →+* ℂ := Complex.ofRealHom
  let B : Matrix n n ℂ := f.mapMatrix A
  let C : Matrix n n ℂ := B + Complex.I • (1 : Matrix n n ℂ)
  have hconj : (starRingEnd ℂ).mapMatrix C = B - Complex.I • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [C, B, f, sub_eq_add_neg]
    · simp [C, B, f, hij]
  have hprod : C * (B - Complex.I • (1 : Matrix n n ℂ)) = f.mapMatrix (A * A + 1) := by
    rw [map_add, map_mul, map_one]
    simp only [C, add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hdet : ((A * A + 1).det : ℂ) = C.det * (starRingEnd ℂ) C.det := by
    rw [RingHom.map_det (starRingEnd ℂ) C, hconj, ← Matrix.det_mul, hprod, ← RingHom.map_det]
    rfl
  rw [Complex.mul_conj] at hdet
  have h : (A * A + 1).det = Complex.normSq C.det := by exact_mod_cast hdet
  rw [h]
  exact Complex.normSq_nonneg _
