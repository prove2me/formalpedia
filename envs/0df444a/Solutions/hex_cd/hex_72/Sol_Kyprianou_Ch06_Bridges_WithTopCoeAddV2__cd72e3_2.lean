-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.WithTopCoeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:07.258478+00:00
-- url     : https://prove2.me/submissions/7f264080-1e65-41bf-a73e-bd3540b6cd52

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a b : NNReal) : ((a + b : NNReal) : WithTop NNReal) = (a : WithTop NNReal) + (b : WithTop NNReal) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
