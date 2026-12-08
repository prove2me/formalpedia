-- Prove2me | solution 2 for WilliamsonShmoys.edge_count_from_euler_and_triangular_faces
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:53.739726+00:00
-- url     : https://prove2.me/submissions/59d6e5d8-2f73-430e-ac64-5c8015661e17

import Mathlib

set_option autoImplicit false
theorem solution
    (n m f : Nat)
    (hLarge : 3 ≤ n)
    (hEuler : n + f = m + 2)
    (hTriangular : 2 * m = 3 * f) :
    m = 3 * n - 6 := by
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
