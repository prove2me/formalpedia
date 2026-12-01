-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtOfLeOfLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:21:30.029329+00:00
-- url     : https://prove2.me/submissions/7f4d0b4d-6119-4832-9da3-18486a197c44

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (hab : a ≤ b) (hbc : b < c) : a < c := by
  exact lt_of_le_of_lt hab hbc
