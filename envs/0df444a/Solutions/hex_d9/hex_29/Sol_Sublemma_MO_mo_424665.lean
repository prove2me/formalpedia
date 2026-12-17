-- Prove2me | solution 1 for Sublemma.MO.mo_424665
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:31:17.255546+00:00
-- url     : https://prove2.me/submissions/c28b4648-1f57-4c34-b9fd-316be3e1b152

import Mathlib

set_option autoImplicit false

theorem solution : ∃ f : ZMod 3 → ZMod 3,
    (∀ x, 2 * f x = f (x+1) + f (x-1)) ∧ f 0 ≠ f 1 := by
  exact ⟨id, by decide, by decide⟩
