-- Prove2me | solution 2 for WilliamsonShmoys.euler_face_count_implies_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:41.04091+00:00
-- url     : https://prove2.me/submissions/c99ade37-a8e7-46ad-94a3-05eb156fb6f2

import Mathlib
set_option autoImplicit false
theorem solution
    (n m f : ℕ)
    (hEuler : n + f = m + 2)
    (hFaces : 3 * f ≤ 2 * m) :
    m + 6 ≤ 3 * n := by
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
