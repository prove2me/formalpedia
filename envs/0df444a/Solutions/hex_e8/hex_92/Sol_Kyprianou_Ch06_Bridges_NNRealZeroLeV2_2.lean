-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.NNRealZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:08.006797+00:00
-- url     : https://prove2.me/submissions/fd0e1a6a-bfd9-4319-8fe5-acb9e7946443

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a : NNReal) : 0 <= a := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
