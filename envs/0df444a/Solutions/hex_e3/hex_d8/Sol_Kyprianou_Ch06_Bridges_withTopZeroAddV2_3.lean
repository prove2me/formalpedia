-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopZeroAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:06.56571+00:00
-- url     : https://prove2.me/submissions/1a5bc5c8-05bf-4c25-a503-96dd7f1260d7

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution (a : WithTop NNReal) : 0 + a = a := by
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
