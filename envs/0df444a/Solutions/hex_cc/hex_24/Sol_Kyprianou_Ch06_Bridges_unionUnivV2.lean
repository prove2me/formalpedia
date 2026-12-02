-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:40:21.752524+00:00
-- url     : https://prove2.me/submissions/179d7026-e17c-47c6-9dce-34a73cf0bf21

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∪ Set.univ = Set.univ := by
  simp
