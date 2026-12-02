-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.complEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:56:10.881935+00:00
-- url     : https://prove2.me/submissions/1126cf55-ccb8-41f2-96fc-17a95ffd8c31

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) : Set.compl (∅ : Set α) = Set.univ := by
  exact Set.compl_empty
