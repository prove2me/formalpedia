-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.mulAssocDiscountProd
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:16:56.392953+00:00
-- url     : https://prove2.me/submissions/35ac87c9-64a9-40b7-a7a4-fc267094563e

import Mathlib
set_option autoImplicit false
theorem solution (a b c : Real) : a * b * c = a * (b * c) :=
  mul_assoc a b c
