-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.NNRealAddTsubSymmV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:35.120291+00:00
-- url     : https://prove2.me/submissions/a9bf7470-2e05-4d60-89b4-0e825d40c9f2

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution (a b : NNReal) : (a + b) - a = b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
