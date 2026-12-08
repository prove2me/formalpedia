-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.subsetInterRightV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:39.28348+00:00
-- url     : https://prove2.me/submissions/9e9df814-3f37-40d6-9ca5-a584ed926944

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S ∩ T ⊆ T := by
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
