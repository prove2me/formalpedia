-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.subsetInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:02:32.827998+00:00
-- url     : https://prove2.me/submissions/729429ed-2cda-402a-ad12-1cc76d0e3d72

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T U : Set α) (h1 : S ⊆ T) (h2 : S ⊆ U) : S ⊆ T ∩ U := by
  exact Set.subset_inter h1 h2
