-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.corona_complete_LQ_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:22:05.936137+00:00
-- url     : https://prove2.me/submissions/42b64239-a671-4457-91b9-a979fbdc4f22

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (n m : Nat) (hm : 2 <= m) :
    n + n * (m - 2) + 2 * n = n * (m + 1) := by
  have h1 : 1 + (m - 2) + 2 = m + 1 := by omega
  calc
    n + n * (m - 2) + 2 * n = n * 1 + n * (m - 2) + n * 2 := by
      rw [Nat.mul_one, Nat.mul_comm 2 n]
    _ = n * (1 + (m - 2)) + n * 2 := by rw [← Nat.mul_add]
    _ = n * (1 + (m - 2) + 2) := (Nat.mul_add n (1 + (m - 2)) 2).symm
    _ = n * (m + 1) := by rw [h1]
