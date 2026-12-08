-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.subsetInterV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:33.954501+00:00
-- url     : https://prove2.me/submissions/d30fab16-1da2-4305-b77a-3227e6c006dd

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T U : Set α) (h1 : S ⊆ T) (h2 : S ⊆ U) : S ⊆ T ∩ U := by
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
