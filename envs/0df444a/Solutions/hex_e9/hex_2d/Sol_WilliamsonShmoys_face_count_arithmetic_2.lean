-- Prove2me | solution 2 for WilliamsonShmoys.face_count_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:08.249994+00:00
-- url     : https://prove2.me/submissions/1d26608a-f668-4bee-83ae-286b17ca1a80

import Mathlib
theorem solution
    (n e f : ℕ)
    (hEuler : n + f = e + 2)
    (hFaces : 3 * f = 2 * e) :
    e + 6 = 3 * n := by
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
