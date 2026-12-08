-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.corona_L_core_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:23:46.543023+00:00
-- url     : https://prove2.me/submissions/275e84b7-b696-4116-b152-6e8d46fa6f0f

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (lam m : Int) :
    (m * lam + (m * m - 1)) * 0 - lam * (-(m + 1)) = (m + 1) * lam := by
  rw [Int.mul_zero, Int.zero_sub, Int.mul_neg, Int.neg_neg, Int.mul_comm]
