-- Prove2me | solution 1 for YM192Core.thm3_casimir_exterior_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:42:20.276369+00:00
-- url     : https://prove2.me/submissions/b6f861eb-c561-4603-b9c1-e25a3cde47dc

import Mathlib

theorem solution (r d : Nat) :
    r * d * (r + d + 1) + r * (r * (r + d)) + r * r
      = r * ((r + d) * (r + d)) + r * (r + d) := by ring
