-- Prove2me | solution 1 for Hodge1Core.fib_div5_iff_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:18:10.108288+00:00
-- url     : https://prove2.me/submissions/b0313c45-c815-4fd0-9eb8-3e9516fcf0bd

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB
import Theorems.hex_d9.hex_cf.Thm_Hodge1Core_fib_mod5_period

open Hodge1Core

theorem solution (n : Nat) :
    (fib (n + 5) % 5 = 0) ↔ (fib n % 5 = 0) := by
  have hp := fib_mod5_period n
  constructor
  · intro h
    omega
  · intro h
    omega
