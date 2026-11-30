-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P82.distance_controls_absolute_trace
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:58:28.555845+00:00
-- url     : https://prove2.me/submissions/70abaeca-21f0-456e-88d1-7966ab1ae6a2

import Definitions.hex_26.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P82
import Mathlib.Tactic

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P82

open scoped BigOperators

local notation "Mat" => Matrix Bool Bool ℂ

/-- Unnumbered §IV, PDF p.4; denominator 2 lies outside the square root. -/
theorem _root_.solution (U V : Mat)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hclose : gateDistance U V < epsilon) :
    |‖Matrix.trace U‖ - ‖Matrix.trace V‖| < 4 * epsilon  := by
  unfold gateDistance at hclose
  set τ := Matrix.trace (U * star V) with hτ
  obtain ⟨z, hz, hzt⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ star z * τ = (‖τ‖ : ℂ) := by
    by_cases h : τ = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · refine ⟨τ / (‖τ‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self (by simpa using h)]
      · have hn : (‖τ‖ : ℂ) ≠ 0 := by simpa using h
        rw [star_div₀]
        rw [show star (‖τ‖:ℂ) = (‖τ‖:ℂ) from Complex.conj_ofReal _, Complex.star_def, div_mul_eq_mul_div, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; field_simp
  set M := U - z • V with hM
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hVV : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have htr : Matrix.trace (M * star M) = 4 - 2 * (‖τ‖ : ℂ) := by
    have e : M * star M = U * star U - star z • (U * star V) - z • (V * star U) + (z * star z) • (V * star V) := by
      rw [hM, star_sub, star_smul, sub_mul, mul_sub, mul_sub]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [mul_comm (star z) z]; abel
    have c : Matrix.trace (V * star U) = star τ := by
      rw [hτ, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
      simp [Matrix.star_eq_conjTranspose]
    rw [e, hzz, hUU, hVV, one_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, c, ← hτ]
    have : z * star τ = (‖τ‖ : ℂ) := by
      have := congrArg star hzt
      rw [star_mul', star_star] at this
      rw [this]; simp
    rw [smul_eq_mul, smul_eq_mul, hzt, this, Matrix.trace_one]
    simp; ring
  have hsum : Matrix.trace (M * star M) = ((∑ i, ∑ j, ‖M i j‖^2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  have hS : (∑ i, ∑ j, ‖M i j‖^2 : ℝ) = 4 - 2 * ‖τ‖ := by
    have := hsum.symm.trans htr
    exact_mod_cast this
  have hb : ‖Matrix.trace M‖^2 ≤ 2 * (4 - 2 * ‖τ‖) := by
    rw [← hS]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_bool]
    have h1 := norm_add_le (M true true) (M false false)
    have h2 := norm_nonneg (M true true + M false false)
    nlinarith [sq_nonneg (‖M true true‖ - ‖M false false‖), sq_nonneg ‖M true false‖, sq_nonneg ‖M false true‖]
  have hlt : 2 - ‖τ‖ < 4 * epsilon^2 := by
    have h1 : Real.sqrt (2 - ‖τ‖) < 2 * epsilon := by linarith
    have := (Real.sqrt_lt' (by linarith)).mp h1
    nlinarith
  have hfin : ‖Matrix.trace M‖ < 4 * epsilon := by
    nlinarith [norm_nonneg (Matrix.trace M)]
  have e : Matrix.trace M = Matrix.trace U - z * Matrix.trace V := by
    rw [hM, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have := abs_norm_sub_norm_le (Matrix.trace U) (z * Matrix.trace V)
  rw [norm_mul, hz, one_mul, ← e] at this
  exact lt_of_le_of_lt this hfin


end QAlgorithms.Papers.Independent.Intakenext100.P82

end

