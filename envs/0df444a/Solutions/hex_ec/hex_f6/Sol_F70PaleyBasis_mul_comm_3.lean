-- Prove2me | solution 1 for F70PaleyBasis.mul_comm_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:30:29.327375+00:00
-- url     : https://prove2.me/submissions/5b0292ac-3ae4-46e7-990c-5e606daa32ac

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem solution (x y z : Int) : x * y * z = x * z * y := by
  rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
