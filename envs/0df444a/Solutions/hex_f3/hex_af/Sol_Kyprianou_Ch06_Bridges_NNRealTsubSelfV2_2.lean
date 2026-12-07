-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.NNRealTsubSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:20.048841+00:00
-- url     : https://prove2.me/submissions/ced78347-9db3-46f8-ba2b-337ee2df8686

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a : NNReal) : a - a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
