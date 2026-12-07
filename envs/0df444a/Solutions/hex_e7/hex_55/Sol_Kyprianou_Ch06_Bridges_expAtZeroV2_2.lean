-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.expAtZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:49.042216+00:00
-- url     : https://prove2.me/submissions/3117cfa8-3664-4472-8148-85607be2c205

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (q : Real) : Real.exp (-q * ((0 : NNReal) : Real)) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
