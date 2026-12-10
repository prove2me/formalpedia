-- Prove2me | solution 2 for YmPotentialScreening.sun_adjoint_dim_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:32:38.64565+00:00
-- url     : https://prove2.me/submissions/6476a6c8-3ff5-4c9f-94b9-972eeccece1f

import Mathlib.Tactic.Ring

theorem solution (k : Nat) :
    (k + 2) * (k + 2) = (k * k + 4 * k + 3) + 1 := by
  ring
