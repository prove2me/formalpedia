-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.memDiffRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:04:59.150496+00:00
-- url     : https://prove2.me/submissions/f00b6422-91f0-4548-8460-790e6f2b7b1f

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) (a : α) (h : a ∈ S \ T) : a ∉ T := by
  exact Set.notMem_of_mem_sdiff h
