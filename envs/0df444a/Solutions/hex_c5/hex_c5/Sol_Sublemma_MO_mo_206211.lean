-- Prove2me | solution 1 for Sublemma.MO.mo_206211
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:23.67468+00:00
-- url     : https://prove2.me/submissions/d3b380ab-e437-49ef-9d46-8b0aaea954d3

import Mathlib

set_option autoImplicit false


theorem solution : (∀ a b c d e f : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
    a*c+b*d=0 → a*e+b*f=0 → c*f-d*e=0) ∧
    ((1:ZMod 2)*1 + 1*1 = 0) := by
  decide
