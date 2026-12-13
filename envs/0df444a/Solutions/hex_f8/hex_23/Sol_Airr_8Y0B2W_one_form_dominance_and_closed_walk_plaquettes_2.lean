-- Prove2me | solution 2 for Airr_8Y0B2W.one_form_dominance_and_closed_walk_plaquettes
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.73219+00:00
-- url     : https://prove2.me/submissions/6af120a7-2467-4890-8134-89fcb9337966

import Mathlib
theorem solution :
    -- 1-form small-alpha worst-case: 7/3 < 5/2  <=>  14 < 15
    -- 1-form directional isotropy ratio: 28/25 < 5/2  <=>  56 < 125
    -- Exact closed-walk plaquette counts:
    --   D4 l=3: 32 triangles * 6 rooted oriented walks = 192
    --   Z4 l=4: 120 tree walks + 6 squares * 8 rooted oriented walks = 168
    --   FP per-plaquette ratio (8 + m^2)/27 crosses 1 at m^2 = 19 (8 + 19 = 27)
    (7 * 2 < 5 * 3) ∧ (28 * 2 < 5 * 25) ∧
    (32 * 6 = 192) ∧ (120 + 6 * 8 = 168) ∧ (8 + 19 = 27) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
