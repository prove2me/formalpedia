-- Prove2me | solution 1 for PrivPrivSPA.frontier_branch_weights
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:57:48.156867+00:00
-- url     : https://prove2.me/submissions/275a87a5-24a8-49d9-b8ab-5526f2d1927b

import Mathlib.Tactic
theorem solution (q c z R : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : 0 ≤ c)
    (hz : 0 < z) (hR : 0 < R) (hM : R < q*c+z) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ q ∧ p < 1 ∧ (p = 0 ∨ R < c) ∧
      (q-p)*c < (1-p)*R ∧ (1-p)*R < (q-p)*c+z := by
  by_cases h : q*c < R
  · exact ⟨0,le_rfl,hq0,by norm_num,Or.inl rfl,by simpa using h,by simpa using hM⟩
  have hqc := le_of_not_gt h
  have hcpos : 0 < c := lt_of_le_of_ne hc (by rintro rfl; simp at hqc; linarith)
  have hRc := hqc.trans_lt (show q*c < c by nlinarith [mul_pos (sub_pos.mpr hq1) hcpos])
  let gap := min z (R*(1-q))/2
  have hg₀ : 0 < gap := half_pos (lt_min hz (mul_pos hR (sub_pos.mpr hq1)))
  have hg₁ : gap < z := by dsimp [gap]; linarith [min_le_left z (R*(1-q))]
  have hg₂ : gap < R*(1-q) := by dsimp [gap]; linarith [min_le_right z (R*(1-q)),mul_pos hR (sub_pos.mpr hq1)]
  let p := (gap+q*c-R)/(c-R)
  have hp₀ : 0 ≤ p := div_nonneg (by linarith) (sub_nonneg.mpr hRc.le)
  have hpq : p < q := (div_lt_iff₀ (sub_pos.mpr hRc)).mpr (by linarith only [hg₂])
  have he : p*(c-R) = gap+q*c-R := div_mul_cancel₀ _ (sub_ne_zero.mpr hRc.ne')
  exact ⟨p,hp₀,hpq.le,hpq.trans hq1,Or.inr hRc,by linarith only [he,hg₀],by linarith only [he,hg₁]⟩
