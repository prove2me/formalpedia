-- Prove2me | solution 2 for maximal_planar_edge_count_euler_arithmetic__p2m_5372b848_7d0c_4e54_bcd1_c004f9c1519b_a3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:24.929503+00:00
-- url     : https://prove2.me/submissions/65c2ad75-d186-4b8f-8c4e-653484c56e18

import Mathlib
set_option autoImplicit false
theorem solution (n e f : ℕ) (hEuler : n + f = e + 2) (hFaces : 3 * f = 2 * e) : 3 * n ≤ e + 6 := by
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
