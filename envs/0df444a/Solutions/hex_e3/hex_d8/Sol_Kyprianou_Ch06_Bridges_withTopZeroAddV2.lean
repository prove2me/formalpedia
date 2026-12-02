-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopZeroAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:51:19.11354+00:00
-- url     : https://prove2.me/submissions/e38c20eb-2569-44d9-a1df-cec536cf7e7d

import Mathlib
set_option autoImplicit false

theorem solution (a : WithTop NNReal) : 0 + a = a := by
  exact zero_add a
