-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.subsetUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:42:28.518896+00:00
-- url     : https://prove2.me/submissions/57744001-eedd-47fb-86ea-878294f08348

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ⊆ Set.univ := by
  exact Set.subset_univ S
