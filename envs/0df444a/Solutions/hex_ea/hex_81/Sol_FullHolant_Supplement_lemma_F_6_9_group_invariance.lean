-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_9_group_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:25:27.04686+00:00
-- url     : https://prove2.me/submissions/d7cab680-9603-4c8c-bf83-8fae400e42b1

import Mathlib

set_option autoImplicit false

theorem solution
    (A D T : Matrix (Fin 2) (Fin 2) ℂ) (μ ν : ℂ)
    (hA : A.transpose * !![0, 1; 1, 0] * A = μ • !![0, 1; 1, 0])
    (hD : D.transpose * !![0, 1; 1, 0] * D = ν • !![0, 1; 1, 0])
    (hAu : IsUnit A.det) (hDu : IsUnit D.det) (hν : ν ≠ 0) :
    (D * A).transpose * !![0, 1; 1, 0] * (D * A) = (ν * μ) • !![0, 1; 1, 0] ∧
    (D⁻¹).transpose * !![0, 1; 1, 0] * D⁻¹ = ν⁻¹ • !![0, 1; 1, 0] ∧
    (D * A)⁻¹ * (D * T * D⁻¹) * (D * A) = A⁻¹ * T * A := by
  have hDi : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDu
  have hiD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDu
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul]
    calc A.transpose * D.transpose * !![0, 1; 1, 0] * (D * A)
        = A.transpose * (D.transpose * !![0, 1; 1, 0] * D) * A := by simp only [Matrix.mul_assoc]
      _ = (ν * μ) • !![0, 1; 1, 0] := by
          rw [hD, Matrix.mul_smul, Matrix.smul_mul, hA, smul_smul]
  · have hDTi : (D⁻¹).transpose * D.transpose = 1 := by
      rw [← Matrix.transpose_mul, hDi, Matrix.transpose_one]
    have key : (D⁻¹).transpose * (D.transpose * !![0, 1; 1, 0] * D) * D⁻¹ = !![0, 1; 1, 0] := by
      calc (D⁻¹).transpose * (D.transpose * !![0, 1; 1, 0] * D) * D⁻¹
          = ((D⁻¹).transpose * D.transpose) * !![0, 1; 1, 0] * (D * D⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = !![0, 1; 1, 0] := by rw [hDTi, hDi, Matrix.one_mul, Matrix.mul_one]
    rw [hD, Matrix.mul_smul, Matrix.smul_mul] at key
    calc (D⁻¹).transpose * !![0, 1; 1, 0] * D⁻¹
        = ν⁻¹ • (ν • ((D⁻¹).transpose * !![0, 1; 1, 0] * D⁻¹)) := by
          rw [smul_smul, inv_mul_cancel₀ hν, one_smul]
      _ = ν⁻¹ • !![0, 1; 1, 0] := by rw [key]
  · rw [Matrix.mul_inv_rev]
    calc A⁻¹ * D⁻¹ * (D * T * D⁻¹) * (D * A)
        = A⁻¹ * (D⁻¹ * D) * T * (D⁻¹ * D) * A := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * T * A := by rw [hiD, Matrix.mul_one, Matrix.mul_one]
