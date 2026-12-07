-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.eqReflNNRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:12.904608+00:00
-- url     : https://prove2.me/submissions/b8a5bc59-867f-483a-b953-ab673f4469c6

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (a : NNReal) : a = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
