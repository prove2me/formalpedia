-- Prove2me | solution 1 for Hodge1Core.cone_cn_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:20:53.217452+00:00
-- url     : https://prove2.me/submissions/8f4b381f-2fb6-4c62-80f0-8e79c35d5bb2

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) (hn : 3 ≤ n) :
    (2 * n - 5) + 5 = 2 * n := by
  omega
