-- Prove2me | solution 2 for WilliamsonShmoys.euler_data_edge_bound__p2m_b0556792_8fbb_42b1_83f9_e49450aba15a_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:44.471113+00:00
-- url     : https://prove2.me/submissions/1eff8016-2e35-445e-addb-942e4c0131cb

import Mathlib
theorem solution
    (n e f l : ℕ)
    (hn : 3 ≤ n)
    (hEuler : n + f = e + 2)
    (hSides : l = 2 * e)
    (hFaces : 3 * f ≤ l) :
    e + 6 ≤ 3 * n := by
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
