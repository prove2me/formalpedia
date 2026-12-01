-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.powSuccDiscountStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:19:19.633738+00:00
-- url     : https://prove2.me/submissions/bab904ca-6de5-40cb-8ae6-2d3ca2ec2105

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) (n : Nat) : a ^ (n + 1) = a ^ n * a :=
  pow_succ a n
