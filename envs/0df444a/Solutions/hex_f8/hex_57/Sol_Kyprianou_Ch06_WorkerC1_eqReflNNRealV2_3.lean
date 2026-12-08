-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.eqReflNNRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.790248+00:00
-- url     : https://prove2.me/submissions/81b47ebd-66c1-4111-8589-629cbb486962

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (a : NNReal) : a = a := by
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
