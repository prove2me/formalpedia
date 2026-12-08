-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.diffSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:38.922746+00:00
-- url     : https://prove2.me/submissions/82523963-17df-4176-9d4e-45551d790cd3

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S \ T ⊆ S := by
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
