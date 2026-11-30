-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.post_measurement_top_eigvec_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:20.642825+00:00
-- url     : https://prove2.me/submissions/9bbef2e7-5df2-461d-bd7f-597dad5e2e13

import Mathlib
import Theorems.hex_be.hex_e5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_le_of_rayleigh
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.OXaux
noncomputable def ψ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 3 / 5 else if p = (1, 1) then 4 / 5 else 0
noncomputable def e : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else 0
noncomputable def ν : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((2 / 5 : ℝ) : ℂ) • vecMulVec e (star e)
noncomputable def ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((3 / 5 : ℝ) : ℂ) • vecMulVec ψ (star ψ) + ν
def v : Fin 2 → ℂ := ![0, 1]
lemma ν_psd : ν.PosSemidef :=
  (posSemidef_vecMulVec_self_star e).smul (by exact_mod_cast (by norm_num : (0:ℝ) ≤ 2 / 5))
lemma ρ_psd : ρ.PosSemidef :=
  ((posSemidef_vecMulVec_self_star ψ).smul (by exact_mod_cast (by norm_num : (0:ℝ) ≤ 3 / 5))).add ν_psd
lemma ρ_trace : ρ.trace = 1 := by
  simp [ρ, ν, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, vecMulVec, ψ, e, map_div₀, map_ofNat]
  norm_num
lemma ψ_norm : star ψ ⬝ᵥ ψ = 1 := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ψ, map_div₀, map_ofNat]
  norm_num
lemma ν_ψ : ν *ᵥ ψ = 0 := by
  ext p
  simp [ν, mulVec, dotProduct, vecMulVec, Fintype.sum_prod_type, Fin.sum_univ_two, ψ, e]
lemma ρ0_eq : (Matrix.of fun i j => ρ (0, i) (0, j) : Matrix (Fin 2) (Fin 2) ℂ) =
    Matrix.diagonal ![(27 / 125 : ℂ), 2 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ, ν, vecMulVec, ψ, e, map_div₀, map_ofNat] <;> norm_num
lemma ν_opnorm : ‖ν‖ ≤ 2 / 5 := by
  apply QuantumOnePCA369.PauliPCA.hermitian_opnorm_le_of_rayleigh ν ν_psd.isHermitian
  intro x
  have h1 : (star x ⬝ᵥ (ν *ᵥ x)).re = 2 / 5 * Complex.normSq (x (0, 1)) := by
    simp [ν, mulVec, dotProduct, vecMulVec, Fintype.sum_prod_type, Fin.sum_univ_two, e,
      Complex.normSq_apply]
    ring
  have h2 : (star x ⬝ᵥ x).re = Complex.normSq (x (0, 0)) + Complex.normSq (x (0, 1)) +
      Complex.normSq (x (1, 0)) + Complex.normSq (x (1, 1)) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_apply]
    ring
  rw [h1, h2, abs_of_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))]
  have := Complex.normSq_nonneg (x (0, 0))
  have := Complex.normSq_nonneg (x (1, 0))
  have := Complex.normSq_nonneg (x (1, 1))
  nlinarith
theorem post_measurement_top_eigvec_orthogonal :
    ∃ (ρ ν : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : Fin 2 × Fin 2 → ℂ) (lam : ℝ)
      (v : Fin 2 → ℂ) (μ : ℝ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧
      ρ = (lam : ℂ) • vecMulVec ψ (star ψ) + ν ∧ 1 / 5 ≤ lam - ‖ν‖ ∧
      (fun i => ψ (0, i)) ≠ 0 ∧ star v ⬝ᵥ v = 1 ∧
      (Matrix.of fun i j => ρ (0, i) (0, j) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = (μ : ℂ) • v ∧
      (∀ w : Fin 2 → ℂ,
        (star w ⬝ᵥ ((Matrix.of fun i j => ρ (0, i) (0, j) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w)).re ≤
          μ * (star w ⬝ᵥ w).re) ∧
      star (fun i => ψ (0, i)) ⬝ᵥ v = 0 := by
  refine ⟨ρ, ν, ψ, 3 / 5, v, 2 / 5, ρ_psd, ρ_trace, ψ_norm, ν_psd, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ν_ψ, dotProduct_zero]
  · have := ν_opnorm; linarith
  · intro h
    have := congrFun h 0
    simp [ψ] at this
  · simp [v, dotProduct, Fin.sum_univ_two]
  · rw [ρ0_eq]
    ext i; fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_two]
  · intro w
    rw [ρ0_eq]
    have h1 : (star w ⬝ᵥ (Matrix.diagonal ![(27 / 125 : ℂ), 2 / 5] *ᵥ w)).re =
        27 / 125 * Complex.normSq (w 0) + 2 / 5 * Complex.normSq (w 1) := by
      simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal, Complex.normSq_apply]
      ring
    have h2 : (star w ⬝ᵥ w).re = Complex.normSq (w 0) + Complex.normSq (w 1) := by
      simp [dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
    rw [h1, h2]
    have := Complex.normSq_nonneg (w 0)
    nlinarith
  · simp [v, ψ, dotProduct, Fin.sum_univ_two]
end QuantumOnePCA369.PauliPCA.OXaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∃ (ρ ν : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : Fin 2 × Fin 2 → ℂ) (lam : ℝ) (v : Fin 2 → ℂ) (μ : ℝ), ρ.PosSemidef ∧ ρ.trace = 1 ∧ star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧ ρ = (lam : ℂ) • vecMulVec ψ (star ψ) + ν ∧ 1 / 5 ≤ lam - ‖ν‖ ∧ (fun i => ψ (0, i)) ≠ 0 ∧ star v ⬝ᵥ v = 1 ∧ (Matrix.of fun i j => ρ (0, i) (0, j) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = (μ : ℂ) • v ∧ (∀ w : Fin 2 → ℂ, (star w ⬝ᵥ ((Matrix.of fun i j => ρ (0, i) (0, j) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w)).re ≤ μ * (star w ⬝ᵥ w).re) ∧ star (fun i => ψ (0, i)) ⬝ᵥ v = 0 :=
  QuantumOnePCA369.PauliPCA.OXaux.post_measurement_top_eigvec_orthogonal
