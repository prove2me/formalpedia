-- Prove2me | solution 1 for YangMillsClassGapCore.s3_migdal_convolution_universal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T20:57:43.518394+00:00
-- url     : https://prove2.me/submissions/ea86931b-643e-4d48-b83b-0bb88d0ac554

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore
theorem solution (a b : Nat) (A B : S3) :
    sumS3 (fun u => s3Kernel a (s3Mul A u) * s3Kernel b (s3Mul (s3Inv u) B))
      = 6 * s3Kernel (a + b) (s3Mul A B) := by
  cases A <;> cases B <;> simp only [sumS3, s3Mul, s3Inv, s3Kernel, s3Chi, Int.pow_add] <;> grind
