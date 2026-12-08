-- Prove2me | solution 2 for WilliamsonShmoys.planar_edge_bound_from_face_count__p2m_c508f2ea_079b_4849_b4cc_0b3b748b75aa_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:38.136575+00:00
-- url     : https://prove2.me/submissions/5b598090-df34-4250-aa14-6ed816590e76

import Mathlib

set_option autoImplicit false
theorem solution (n e f : Nat)
    (hn : 3 ≤ n)
    (heuler : e + 2 = n + f)
    (hdegree : 3 * f ≤ 2 * e) :
    e ≤ 3 * n - 6 := by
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
