-- Prove2me | solution 1 for Hodge1Core.five_not_both_fib_and_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:18:43.240192+00:00
-- url     : https://prove2.me/submissions/01fcb882-0f83-42b8-aa3d-eff3aca2b36f

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB
import Theorems.hex_5a.hex_fc.Thm_Hodge1Core_fib_div5_iff

open Hodge1Core

theorem solution (n : Nat) :
    ¬ (fib n % 5 = 0 ∧ (n + 1) % 5 = 0) := by
  intro ⟨h1, h2⟩
  have h0 : n % 5 = 0 := (fib_div5_iff n).mp h1
  omega
