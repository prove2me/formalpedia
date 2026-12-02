-- Prove2me | solution 1 for SpecialRelativity.lorentz_group
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:16.852852+00:00
-- url     : https://prove2.me/submissions/8bd1b7c5-3fcc-4676-9184-9c0b987f061b

import Definitions.hex_b6.hex_24.Def_SpecialRelativity

set_option autoImplicit false


open SpecialRelativity Matrix

private lemma metric_square : etaM * etaM = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [etaM, Matrix.diagonal_mul_diagonal]
  have hh : (fun i : Fin 4 => minkDiag i * minkDiag i) = fun _ => (1 : ℝ) := by
    funext i
    by_cases hi : i = 0 <;> simp [minkDiag, hi]
  rw [hh, Matrix.diagonal_one]

theorem solution (A B : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsLorentz A) (hB : IsLorentz B) :
    IsLorentz (A * B) ∧ IsLorentz (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧ IsUnit A.det ∧
      IsLorentz A⁻¹ := by
  have ha : Aᵀ * etaM * A = etaM := hA
  have hb : Bᵀ * etaM * B = etaM := hB
  have hleft : (etaM * Aᵀ * etaM) * A = 1 := by
    calc
      (etaM * Aᵀ * etaM) * A = etaM * (Aᵀ * etaM * A) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ha, metric_square]
  have hd : IsUnit A.det := Matrix.isUnit_det_of_left_inverse hleft
  refine ⟨?_, ?_, hd, ?_⟩
  · change (A * B)ᵀ * etaM * (A * B) = etaM
    calc
      (A * B)ᵀ * etaM * (A * B) = Bᵀ * (Aᵀ * etaM * A) * B := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = etaM := by rw [ha]; exact hb
  · simp [IsLorentz]
  · change A⁻¹ᵀ * etaM * A⁻¹ = etaM
    calc
      A⁻¹ᵀ * etaM * A⁻¹ = A⁻¹ᵀ * (Aᵀ * etaM * A) * A⁻¹ := by rw [ha]
      _ = (A * A⁻¹)ᵀ * etaM * (A * A⁻¹) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = etaM := by rw [Matrix.mul_nonsing_inv A hd]; simp

