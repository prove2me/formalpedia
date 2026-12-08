-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.corona_empty_LQ_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:21:49.184989+00:00
-- url     : https://prove2.me/submissions/3098ae4c-e41f-4ac1-9138-7df99e6b05fb

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (n m : Nat) :
    m * n + n = n * (m + 1) := by
  calc
    m * n + n = n * m + n * 1 := by rw [Nat.mul_comm m n, Nat.mul_one]
    _ = n * (m + 1) := (Nat.mul_add n m 1).symm
