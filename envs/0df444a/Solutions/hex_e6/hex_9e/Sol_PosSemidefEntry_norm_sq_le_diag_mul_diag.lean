-- Prove2me | solution 1 for PosSemidefEntry.norm_sq_le_diag_mul_diag
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:09:41.700404+00:00
-- url     : https://prove2.me/submissions/fb8a3266-62fd-40f1-91df-fce48c176122

import Mathlib

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*}

/-- Cauchy–Schwarz for the entries of a positive semidefinite matrix. -/
theorem psd_norm_sq_le {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
  classical
  have hA0 : 0 ≤ (M i i).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := i))).1
  have hB0 : 0 ≤ (M j j).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := j))).1
  have hjj_im : (M j j).im = 0 := by
    have := (Complex.le_def.mp (hM.diag_nonneg (i := j))).2
    simpa using this.symm
  have hii_im : (M i i).im = 0 := by
    have := (Complex.le_def.mp (hM.diag_nonneg (i := i))).2
    simpa using this.symm
  have hji : M j i = (starRingEnd ℂ) (M i j) := by
    have h := hM.1.apply j i
    simpa using h.symm
  have hnorm : ‖M i j‖ ^ 2 = (M i j).re ^ 2 + (M i j).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have key : ∀ t : ℝ,
      0 ≤ ((M i j).re ^ 2 + (M i j).im ^ 2) * (M i i).re
        - 2 * t * ((M i j).re ^ 2 + (M i j).im ^ 2) + t ^ 2 * (M j j).re := by
    intro t
    have hS := (hM.submatrix ![i, j]).dotProduct_mulVec_nonneg ![M i j, -(t : ℂ)]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def] at hS
    rw [hji] at hS
    have hre := (Complex.le_def.mp hS).1
    simp only [Complex.zero_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im] at hre
    nlinarith [hre, hii_im, hjj_im]
  rw [hnorm]
  set p : ℝ := (M i j).re ^ 2 + (M i j).im ^ 2 with hp
  have hp0 : 0 ≤ p := by positivity
  rcases eq_or_lt_of_le hp0 with hzero | hpos
  · nlinarith [mul_nonneg hA0 hB0]
  · rcases eq_or_lt_of_le hB0 with hB00 | hBpos
    · exfalso
      have h1 := key ((M i i).re / 2 + 1)
      rw [← hB00] at h1
      nlinarith [h1, hpos]
    · have h1 := key (p / (M j j).re)
      have h4 : 0 ≤ (p * (M i i).re - 2 * (p / (M j j).re) * p
          + (p / (M j j).re) ^ 2 * (M j j).re) * (M j j).re := mul_nonneg h1 hB0
      have h5 : (p * (M i i).re - 2 * (p / (M j j).re) * p
          + (p / (M j j).re) ^ 2 * (M j j).re) * (M j j).re
          = p * ((M i i).re * (M j j).re) - p ^ 2 := by
        field_simp
        ring
      rw [h5] at h4
      by_contra hcon
      push_neg at hcon
      nlinarith [h4, hpos, mul_lt_mul_of_pos_left hcon hpos]



theorem solution {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := psd_norm_sq_le hM i j

end
