-- Prove2me | Theorems.hex_39.hex_fb.Thm_Kyprianou_Ch06_WorkerC1_renewalExpectationPow
-- name    : Kyprianou.Ch06.WorkerC1.renewalExpectationPow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:07:02.683161+00:00
-- url     : https://prove2.me/theorems/39fb2bd9-f777-52c5-aec8-55bf2b9479cb
-- title:
--   Renewal expectation power from multiplicative step
-- statement:
--   If e 0 = 1 and each step multiplies by a, then e i = a^i. Isolates the hExpPow induction from hRenew in the 93e42cef mesh proof.
-- source:
--   Induction step of hExpPow in work_fix30.lean for 93e42cef; feeds secondMomentFromRenewalBound which assumes E[D_i]=a^i.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.renewalExpectationPow (e : Nat → Real) (a : Real) (h0 : e 0 = 1) (hstep : ∀ i, e (i + 1) = e i * a) : ∀ i, e i = a ^ i := by sorry
