-- Prove2me | solution 1 for FRouting.fact_3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:28:48.974837+00:00
-- url     : https://prove2.me/submissions/cf539863-2145-4d2d-a992-5d102de9f133

import Definitions.hex_4b.hex_46.Def_FRouting_Phi

set_option autoImplicit false

open Matrix
open scoped Kronecker

open FRouting in
theorem solution (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    star (phiVec d) ⬝ᵥ ((A ⊗ₖ B) *ᵥ phiVec d) = (1 / (d : ℂ)) * ∑ i, ∑ j, A i j * B i j ∧
    (1 / (d : ℂ)) * ∑ i, ∑ j, A i j * B i j = (1 / (d : ℂ)) * ∑ i, ∑ j, A i j * Bᵀ j i ∧
    (1 / (d : ℂ)) * ∑ i, ∑ j, A i j * Bᵀ j i = (1 / (d : ℂ)) * (A * Bᵀ).trace := by
  refine ⟨?_, ?_, ?_⟩
  · set c : ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹ with hc
    have hcc : star c * c = 1 / (d : ℂ) := by
      rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg d)]
      simp
    simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Pi.star_apply,
      phiVec, ← hc]
    simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcc]; ring
  · simp [Matrix.transpose_apply]
  · simp [Matrix.trace, Matrix.mul_apply]

