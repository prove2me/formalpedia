-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteCountableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:46:00.895527+00:00
-- url     : https://prove2.me/submissions/302f1e39-78ac-4621-9633-d0670cf8d5b4

import Mathlib
set_option autoImplicit false

theorem solution {α : Type} (s : Set α) (h : s.Finite) : s.Countable := by
  exact h.countable
