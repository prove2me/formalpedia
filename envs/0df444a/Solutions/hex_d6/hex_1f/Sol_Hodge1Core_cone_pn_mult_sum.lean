-- Prove2me | solution 1 for Hodge1Core.cone_pn_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:20:41.665909+00:00
-- url     : https://prove2.me/submissions/a2859a33-e87a-45f5-8463-e9fa6f079544

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) (hn : 2 ≤ n) :
    (2 * n - 4) + 3 = 2 * n - 1 := by
  omega
