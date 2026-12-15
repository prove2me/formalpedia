-- Prove2me | solution 1 for ModiDiscord.dqc1_output
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:31:52.190781+00:00
-- url     : https://prove2.me/submissions/1d7af913-8fc1-4021-963c-7e9c5d7865fc

import Definitions.hex_27.hex_ed.Def_ModiDiscord_DQC1

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

lemma controlledU_eq {n : ℕ} (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    controlledU U = Matrix.single 0 0 1 ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) +
      Matrix.single 1 1 1 ⊗ₖ U := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> simp [controlledU]

lemma hadamard_conj (α : ℝ) : hadamard * controlState α * hadamardᴴ =
    !![1 / 2, (α : ℂ) / 2; (α : ℂ) / 2, 1 / 2] := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, controlState, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, Matrix.single_apply, Matrix.one_apply] <;>
    first | linear_combination h2 | linear_combination (α : ℂ) * h2

lemma dqc1Output_eq {n : ℕ} (α : ℝ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hU : U * Uᴴ = 1) :
    dqc1Output α U = (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))) +
      ((α : ℂ) / 2) • (Matrix.single 0 1 1 ⊗ₖ (((2 : ℂ) ^ n)⁻¹ • Uᴴ) +
        Matrix.single 1 0 1 ⊗ₖ (((2 : ℂ) ^ n)⁻¹ • U)) := by
  have e : dqc1Output α U = controlledU U * ((hadamard ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) *
      (controlState α ⊗ₖ (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))) *
      (hadamard ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))ᴴ) * (controlledU U)ᴴ := by
    simp only [dqc1Output, Matrix.mul_assoc]
  rw [e, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hadamard_conj, controlledU_eq]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.add_mul,
    Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul, hU]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply]

lemma traceRight_kron {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    QAlgorithms.traceRight (A ⊗ₖ B) = Matrix.trace B • A := by
  ext i j
  simp [QAlgorithms.traceRight, Matrix.trace, Finset.mul_sum, mul_comm]

lemma traceRight_out {n : ℕ} (α : ℝ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hU : U * Uᴴ = 1) :
    QAlgorithms.traceRight (dqc1Output α U) =
      !![1 / 2, (α : ℂ) / 2 * (Matrix.trace Uᴴ / 2 ^ n);
        (α : ℂ) / 2 * (Matrix.trace U / 2 ^ n), 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dqc1Output_eq α U hU, QAlgorithms.traceRight, Matrix.one_apply, Matrix.trace,
      Matrix.single_apply] <;>
    first
    | (simp only [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring)
    | field_simp

end ModiDiscord

open ModiDiscord in
theorem solution (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    Matrix.trace (pauliX * QAlgorithms.traceRight (dqc1Output α U)) =
        ((α * (Matrix.trace U).re / 2 ^ n : ℝ) : ℂ) ∧
    Matrix.trace (pauliY * QAlgorithms.traceRight (dqc1Output α U)) =
        ((α * (Matrix.trace U).im / 2 ^ n : ℝ) : ℂ) ∧
    dqc1Output 1 U = (1 / 2 : ℂ) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (((2 : ℂ) ^ n)⁻¹ •
            (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) +
          Matrix.single 0 1 1 ⊗ₖ (((2 : ℂ) ^ n)⁻¹ • Uᴴ) +
          Matrix.single 1 0 1 ⊗ₖ (((2 : ℂ) ^ n)⁻¹ • U)) ∧
    QAlgorithms.traceRight (dqc1Output 1 U) = (1 / 2 : ℂ) •
        !![1, Matrix.trace Uᴴ / 2 ^ n; Matrix.trace U / 2 ^ n, 1] := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have htr : Matrix.trace Uᴴ = star (Matrix.trace U) := Matrix.trace_conjTranspose U
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [traceRight_out α U hUU, htr]
    generalize Matrix.trace U = t
    simp [Matrix.trace, pauliX, Fin.sum_univ_two]
    have h := Complex.add_conj t
    push_cast at h
    linear_combination (α / 2 / 2 ^ n : ℂ) * h
  · rw [traceRight_out α U hUU, htr]
    generalize Matrix.trace U = t
    simp [Matrix.trace, pauliY, Fin.sum_univ_two]
    have h := Complex.sub_conj t
    push_cast at h
    linear_combination (-(α / 2 / 2 ^ n * Complex.I) : ℂ) * h -
      (α / 2 ^ n * t.im : ℂ) * Complex.I_sq
  · rw [dqc1Output_eq 1 U hUU]
    simp only [Complex.ofReal_one, smul_add, add_assoc, one_div]
  · rw [traceRight_out 1 U hUU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
