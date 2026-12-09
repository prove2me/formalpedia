-- Prove2me | solution 1 for WalkingCat.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:40:52.198499+00:00
-- url     : https://prove2.me/submissions/5647f403-be80-48d0-b4aa-b5eef9b98e22

import Mathlib
import Definitions.hex_a9.hex_7e.Def_WalkingCat_Gates
import Definitions.hex_94.hex_1c.Def_WalkingCat_Fig8Circuits

set_option linter.unusedSimpArgs false

namespace WalkingCat
open Matrix
open scoped Kronecker

lemma expPi4 : Complex.exp (↑Real.pi / 4 * Complex.I) = ((√2 : ℝ) : ℂ) / 2 + ((√2 : ℝ) : ℂ) / 2 * Complex.I := by
  rw [show (↑Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

lemma sqrt_two_sub : √(2 - √2) = (√2 - 1) * √(2 + √2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  rw [← Real.sqrt_sq (show 0 ≤ √2 - 1 by linarith), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; linear_combination (-√2) * h2

lemma sqrt_two_add_pos : 0 < √(2 + √2) := Real.sqrt_pos.2 (by positivity)

lemma ne_re (z : ℂ) (h : z.re ≠ 0) : z ≠ 0 := fun h' => h (by simp [h'])
lemma ne_im (z : ℂ) (h : z.im ≠ 0) : z ≠ 0 := fun h' => h (by simp [h'])

/-- `a = √(2+√2)`, `b = √(2-√2)` as complex numbers. -/
noncomputable abbrev ca : ℂ := ((√(2 + √2) : ℝ) : ℂ)
noncomputable abbrev cb : ℂ := ((√(2 - √2) : ℝ) : ℂ)

lemma c1 : (ca + Complex.I * cb) / 4 ≠ 0 := ne_re _ (by simp; exact sqrt_two_add_pos.ne')
lemma c2 : (cb - Complex.I * ca) / 4 ≠ 0 := ne_im _ (by simp; exact sqrt_two_add_pos.ne')
lemma c3 : (cb + Complex.I * ca) / 4 ≠ 0 := ne_im _ (by simp; exact sqrt_two_add_pos.ne')
lemma c4 : (ca - Complex.I * cb) / 4 ≠ 0 := ne_re _ (by simp; exact sqrt_two_add_pos.ne')

lemma hr2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
lemma hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
lemma hI4 : Complex.I ^ 4 = 1 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
lemma hr3 : ((√2 : ℝ) : ℂ) ^ 3 = 2 * ((√2 : ℝ) : ℂ) := by rw [pow_succ, hr2]
lemma hr0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'


end WalkingCat

open WalkingCat Matrix
open scoped Kronecker

theorem solution : Implements circuitA ketH ketPlus gateT.conjTranspose := by
  rintro ⟨_ | _, _ | _⟩
  · exact ⟨_, c1, fun ψ => by
      funext ⟨i, j⟩
      have := hr2; have := hr0
      fin_cases i <;> fin_cases j <;>
      simp [circuitA, circuitB, ifNontrivial, measProj, pauliX, pauliY, pauliZ, gateS, gateT, ketH, ketPlus, tensorVec,
        PauliMatrix.pauliMatrix, ca, cb, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, expPi4, sqrt_two_sub] <;>
      field_simp <;> ring_nf <;> simp only [hr2, hr3, hI3, hI4, Complex.I_sq] <;> ring_nf⟩
  · exact ⟨_, c2, fun ψ => by
      funext ⟨i, j⟩
      have := hr2; have := hr0
      fin_cases i <;> fin_cases j <;>
      simp [circuitA, circuitB, ifNontrivial, measProj, pauliX, pauliY, pauliZ, gateS, gateT, ketH, ketPlus, tensorVec,
        PauliMatrix.pauliMatrix, ca, cb, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, expPi4, sqrt_two_sub] <;>
      field_simp <;> ring_nf <;> simp only [hr2, hr3, hI3, hI4, Complex.I_sq] <;> ring_nf⟩
  · exact ⟨_, c3, fun ψ => by
      funext ⟨i, j⟩
      have := hr2; have := hr0
      fin_cases i <;> fin_cases j <;>
      simp [circuitA, circuitB, ifNontrivial, measProj, pauliX, pauliY, pauliZ, gateS, gateT, ketH, ketPlus, tensorVec,
        PauliMatrix.pauliMatrix, ca, cb, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, expPi4, sqrt_two_sub] <;>
      field_simp <;> ring_nf <;> simp only [hr2, hr3, hI3, hI4, Complex.I_sq] <;> ring_nf⟩
  · exact ⟨_, c4, fun ψ => by
      funext ⟨i, j⟩
      have := hr2; have := hr0
      fin_cases i <;> fin_cases j <;>
      simp [circuitA, circuitB, ifNontrivial, measProj, pauliX, pauliY, pauliZ, gateS, gateT, ketH, ketPlus, tensorVec,
        PauliMatrix.pauliMatrix, ca, cb, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, expPi4, sqrt_two_sub] <;>
      field_simp <;> ring_nf <;> simp only [hr2, hr3, hI3, hI4, Complex.I_sq] <;> ring_nf⟩
