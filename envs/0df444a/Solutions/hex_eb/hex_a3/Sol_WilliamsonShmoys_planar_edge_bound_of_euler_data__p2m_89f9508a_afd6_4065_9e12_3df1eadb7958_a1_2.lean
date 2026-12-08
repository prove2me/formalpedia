-- Prove2me | solution 2 for WilliamsonShmoys.planar_edge_bound_of_euler_data__p2m_89f9508a_afd6_4065_9e12_3df1eadb7958_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:42.617735+00:00
-- url     : https://prove2.me/submissions/7ba2939e-f31e-4439-b775-0c3f03a34ce4

import Mathlib
theorem solution
    (n m f : ℕ) (hn : 3 ≤ n) (hEuler : n + f = m + 2)
    (hFaces : 3 * f ≤ 2 * m) :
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
