-- Prove2me | solution 2 for WilliamsonShmoys.planar_face_count_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:53.516519+00:00
-- url     : https://prove2.me/submissions/ef641c2d-faaf-4fad-8495-3371a84173dc

import Mathlib

set_option autoImplicit false
theorem solution
    (n m f : ℕ)
    (hn : 3 ≤ n)
    (hEuler : n + f = m + 2)
    (hPerimeter : 3 * f ≤ 2 * m) :
    m ≤ 3 * n - 6 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
