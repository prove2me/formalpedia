-- Prove2me | solution 1 for StandardModelLagrangian.mixing_matrix_unitary
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:08:03.910833+00:00
-- url     : https://prove2.me/submissions/c12d3f0a-e0c9-4b0b-8769-b6dd55b0adbd

import Mathlib
import Definitions.hex_7c.hex_34.Def_StandardModelLagrangian_Mass

open scoped Matrix
open StandardModelLagrangian

lemma sml_cFactor_sq {s : ℝ} (h : |s| ≤ 1) : cFactor s ^ 2 = 1 - s ^ 2 := by
  unfold cFactor
  rw [Real.sq_sqrt]
  nlinarith [abs_le.mp h, sq_abs s, abs_nonneg s]

lemma sml_rot_mem {c s : ℝ} (h : c ^ 2 = 1 - s ^ 2) :
    !![(1 : ℂ), 0, 0; 0, (c : ℂ), (s : ℂ); 0, (-s : ℂ), c] ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have h' : (c : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by exact_mod_cast h
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
    first | linear_combination h' | linear_combination -h' | ring

lemma sml_rot13_mem {c s : ℝ} (h : c ^ 2 = 1 - s ^ 2) :
    !![(c : ℂ), 0, (s : ℂ); 0, 1, 0; (-s : ℂ), 0, c] ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have h' : (c : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by exact_mod_cast h
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
    first | linear_combination h' | linear_combination -h' | ring

lemma sml_rot12_mem {c s : ℝ} (h : c ^ 2 = 1 - s ^ 2) :
    !![(c : ℂ), (s : ℂ), 0; (-s : ℂ), c, 0; 0, 0, 1] ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have h' : (c : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by exact_mod_cast h
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
    first | linear_combination h' | linear_combination -h' | ring

lemma sml_phase_mem (x : ℝ) :
    !![Complex.exp (-Complex.I * x / 2), 0, 0; 0, 1, 0; 0, 0, Complex.exp (Complex.I * x / 2)]
      ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have key : ∀ t : ℝ, (starRingEnd ℂ) (Complex.exp (t * Complex.I)) *
      Complex.exp (t * Complex.I) = 1 := by
    intro t
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have e1 : -(Complex.I * x) / 2 = ((-x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e2 : Complex.I * x / 2 = ((x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h1 := key (-x / 2)
  have h2 := key (x / 2)
  rw [← e1] at h1
  rw [← e2] at h2
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2]

theorem solution (δ s12 s13 s23 : ℝ)
    (h12 : |s12| ≤ 1) (h13 : |s13| ≤ 1) (h23 : |s23| ≤ 1) :
    star (paramV δ s12 s13 s23) * paramV δ s12 s13 s23 = 1 := by
  rw [← Matrix.mem_unitaryGroup_iff']
  have hp : !![Complex.exp (Complex.I * δ / 2), 0, 0; 0, 1, 0; 0, 0, Complex.exp (-Complex.I * δ / 2)]
      ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    have := sml_phase_mem (-δ)
    simpa using this
  unfold paramV
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (sml_rot_mem (sml_cFactor_sq h23)) (sml_phase_mem δ)) (sml_rot13_mem (sml_cFactor_sq h13)))
    hp) (sml_rot12_mem (sml_cFactor_sq h12))
