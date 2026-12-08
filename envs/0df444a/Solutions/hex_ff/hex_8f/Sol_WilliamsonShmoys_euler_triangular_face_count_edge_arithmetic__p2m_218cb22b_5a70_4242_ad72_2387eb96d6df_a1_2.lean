-- Prove2me | solution 2 for WilliamsonShmoys.euler_triangular_face_count_edge_arithmetic__p2m_218cb22b_5a70_4242_ad72_2387eb96d6df_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:41.922625+00:00
-- url     : https://prove2.me/submissions/0f2a545e-20dd-4695-9ac7-25d7a04e4b3c

import Mathlib

set_option autoImplicit false
theorem solution
    (f n e : ℕ)
    (hEuler : f + n = e + 2)
    (hIncidence : 3 * f = 2 * e) :
    3 * n ≤ e + 6 := by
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
