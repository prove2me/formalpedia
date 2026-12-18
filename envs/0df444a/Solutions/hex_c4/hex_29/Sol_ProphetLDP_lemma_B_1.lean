-- Prove2me | solution 1 for ProphetLDP.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:10:23.398157+00:00
-- url     : https://prove2.me/submissions/45d58c69-a8aa-47c7-8638-5855a4e52c54

import Mathlib

theorem solution (p r : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (y : ℝ) (hy : 0 ≤ y) :
    let α := p * r / (p + (1 - p) * r)
    let lam := 1 - α / p
    α * max y 1 ≤ lam * r + (1 - lam) * (p * max y r + (1 - p) * min y r) := by
  rcases hp with ⟨hp,hp'⟩
  rcases hr with ⟨hr,hr'⟩
  let d := p + (1-p)*r
  have h1 : 0 ≤ 1-p := by linarith
  have hd : 0 < d := add_pos_of_pos_of_nonneg hp (mul_nonneg h1 hr)
  have hcancel : p*r/d/p = r/d := by field_simp
  change p*r/d * max y 1 ≤ (1-p*r/d/p)*r + (1-(1-p*r/d/p)) * _
  rw [hcancel]
  rw [sub_sub_cancel]
  by_cases hyr : y ≤ r
  · rw [max_eq_right (hyr.trans hr'), max_eq_right hyr, min_eq_left hyr]
    field_simp [hd]
    dsimp [d]
    nlinarith [mul_nonneg (mul_nonneg hr h1) hy]
  · have hry := le_of_not_ge hyr
    rw [max_eq_left hry, min_eq_right hry]
    by_cases hy1 : y ≤ 1
    · rw [max_eq_right hy1]
      field_simp [hd]
      dsimp [d]
      nlinarith [mul_nonneg (mul_nonneg hr hp.le) (sub_nonneg.mpr hry),
        mul_nonneg (sq_nonneg r) h1]
    · rw [max_eq_left (le_of_not_ge hy1)]
      field_simp [hd]
      dsimp [d]
      nlinarith [mul_nonneg (mul_nonneg hr hp.le) (sub_nonneg.mpr hr'),
        mul_nonneg (sq_nonneg r) h1]
