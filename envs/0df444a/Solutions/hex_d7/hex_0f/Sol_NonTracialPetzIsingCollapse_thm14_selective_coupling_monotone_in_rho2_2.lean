-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm14_selective_coupling_monotone_in_rho2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:59:40.437629+00:00
-- url     : https://prove2.me/submissions/0badbd65-1eb7-45da-9bcc-98609a8e584a

import Mathlib.Tactic
theorem solution (r1 r2 : Int) :
    (r1 - 1) * (r2 + 1) < (r2 - 1) * (r1 + 1) ↔ r1 < r2 := by
  constructor <;> intro h <;> nlinarith
