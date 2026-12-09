-- Prove2me | solution 1 for CoronaSNFCore.bezout_unimodular_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:07:13.27198+00:00
-- url     : https://prove2.me/submissions/63355cd4-03e5-434e-9ebd-b56903355349

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (x : Int) :
    (1 : Int) * 1 - 0 * (-x) = 1 := by
  rw [Int.zero_mul]
  rfl
