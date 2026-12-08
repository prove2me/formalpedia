-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.memDiffRightV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:42.152601+00:00
-- url     : https://prove2.me/submissions/157387ef-a4d0-4370-9ec8-4c266e836429

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) (a : α) (h : a ∈ S \ T) : a ∉ T := by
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
