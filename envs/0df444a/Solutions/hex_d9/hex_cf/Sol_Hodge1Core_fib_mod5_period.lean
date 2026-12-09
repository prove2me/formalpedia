-- Prove2me | solution 1 for Hodge1Core.fib_mod5_period
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:17:53.410753+00:00
-- url     : https://prove2.me/submissions/a518369c-d6f6-4a55-83d4-0dc098e31ae3

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) :
    fib (n + 5) % 5 = (3 * fib n) % 5 := by
  induction n with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      simp only [fib]
      omega
