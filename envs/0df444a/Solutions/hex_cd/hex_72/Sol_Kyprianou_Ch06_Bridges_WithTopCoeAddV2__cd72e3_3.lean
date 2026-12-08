-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.WithTopCoeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:22.062822+00:00
-- url     : https://prove2.me/submissions/8b141ba7-f9ee-4ccf-917e-04f18d14bf55

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a b : NNReal) : ((a + b : NNReal) : WithTop NNReal) = (a : WithTop NNReal) + (b : WithTop NNReal) := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
