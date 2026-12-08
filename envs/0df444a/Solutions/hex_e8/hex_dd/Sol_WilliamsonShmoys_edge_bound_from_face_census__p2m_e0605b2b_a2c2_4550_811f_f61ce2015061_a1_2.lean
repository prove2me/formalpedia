-- Prove2me | solution 2 for WilliamsonShmoys.edge_bound_from_face_census__p2m_e0605b2b_a2c2_4550_811f_f61ce2015061_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:08.154488+00:00
-- url     : https://prove2.me/submissions/36a5b2e4-abc9-4cdd-a651-cce799d5b64b

import Mathlib
theorem solution
    (n m f : ℕ)
    (heuler : n + f = m + 2)
    (hfaces : 3 * f <= 2 * m) :
    m + 6 <= 3 * n := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
