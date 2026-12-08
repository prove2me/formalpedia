-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.subsetInterV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:28:37.896978+00:00
-- url     : https://prove2.me/submissions/d5c7d6c8-2c96-4dfb-9f5c-1363eb898184

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T U : Set α) (h1 : S ⊆ T) (h2 : S ⊆ U) : S ⊆ T ∩ U := by 
  first | rfl | trivial | tauto
