-- Prove2me | solution 1 for QuantumSchrijver.thm_q3_f3_elementary_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:45:45.598646+00:00
-- url     : https://prove2.me/submissions/f8080dd9-5215-423c-8e21-6678b7b9ee36

import Mathlib.Tactic
set_option autoImplicit false

theorem solution (a b c S : Int) (hsum : a + b + c = S) :
    4 * (a * (a * a) + b * (b * b) + c * (c * c)) - 3 * (S * (a * a + b * b + c * c)) + S * (S * S) =
      2 * (S * (S * S) - 3 * (S * (a * b + b * c + c * a)) + 6 * (a * (b * c))) := by
  subst hsum; ring
