-- Prove2me | solution 1 for CartesianChebyshevSNFCore.cycle_2x2_block_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:34:57.499543+00:00
-- url     : https://prove2.me/submissions/60dd76ed-5e8f-45ba-911b-b52ddf6b457a

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (y um1 um2 um3 : Int)
    (hcass : um1 * um3 - um2 * um2 = -1) :
    (y + um3) * um1 - (1 + um2) * (1 + um2) = y * um1 - 2 * um2 - 2 := by
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  have hcomm : um3 * um1 = um1 * um3 := Int.mul_comm um3 um1
  omega
