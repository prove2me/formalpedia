-- Prove2me | solution 1 for Sublemma.MO.mo_311595
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:21.907396+00:00
-- url     : https://prove2.me/submissions/87a05ffa-146e-4049-a310-74fe9b07bf6c

import Mathlib
import Definitions.hex_b6.hex_e6.Def_Sublemma_Rem_mo_311595

set_option autoImplicit false

open Problem

open Problem

namespace Problem.Aux

theorem s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem q_eq : -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) = (7 - 4 * Real.sqrt 3) / 2 := by
  have h : 0 < Real.sqrt 3 + 2 := by positivity
  field_simp
  nlinarith [s3]

theorem q_pos : 0 ≤ (7 - 4 * Real.sqrt 3) / 2 := by
  have : 4 * Real.sqrt 3 ≤ 7 := by
    have h0 := Real.sqrt_nonneg 3
    nlinarith [s3]
  linarith

theorem q_le : (7 - 4 * Real.sqrt 3) / 2 ≤ 1 / 2 := by
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith [s3]

theorem Xd : X = Matrix.diagonal ![1 / 2, (7 - 4 * Real.sqrt 3) / 2] := by
  rw [X, q_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem hT : A.transpose = !![-1, (Real.sqrt 3 - 2) / 2; (Real.sqrt 3 + 2) / 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A]

theorem AXe : -(A * X + X * A.transpose) = Matrix.diagonal ![1, 0] := by
  rw [hT]
  have hA : A = !![-1, (Real.sqrt 3 + 2) / 2; (Real.sqrt 3 - 2) / 2, 0] := rfl
  have hX : X = !![1 / 2, 0; 0, (7 - 4 * Real.sqrt 3) / 2] := by rw [X, q_eq]
  rw [hA, hX, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> nlinarith [s3]

theorem Ie : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X
    = Matrix.diagonal ![0, 1 / 2 - (7 - 4 * Real.sqrt 3) / 2] := by
  rw [X, q_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

end Problem.Aux

theorem solution :
    A.trace = -1 ∧ A.charpoly = (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 ∧
    X.PosSemidef ∧ (-(A * X + X * A.transpose)).PosSemidef ∧
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X).PosSemidef ∧
    (A * X).trace = -1 / 2 := by
  open Problem.Aux in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A, Matrix.trace_fin_two]
  · rw [Matrix.charpoly_fin_two]
    simp only [A, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp
    have h3 := s3
    have h4 : (Real.sqrt 3 + 2) / 2 * ((Real.sqrt 3 - 2) / 2) = -1 / 4 := by nlinarith [h3]
    rw [← map_mul, h4]
    have hC : (Polynomial.C (2⁻¹ : ℝ)) ^ 2 = Polynomial.C (1 / 4) := by
      rw [← map_pow]; norm_num
    have h2 : (2 : Polynomial ℝ) * Polynomial.C (2⁻¹ : ℝ) = 1 := by
      rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm, ← map_mul]; norm_num
    have h5 : Polynomial.C (-1 / 4 : ℝ) = -Polynomial.C (1 / 4) := by
      rw [← map_neg]; norm_num
    rw [h5]
    linear_combination (-Polynomial.X) * h2 - hC
  · rw [Xd, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp <;> exact q_pos
  · rw [AXe, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  · rw [Ie, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
    linarith [q_le, q_pos]
  · rw [Matrix.trace_fin_two]
    simp [A, X, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
