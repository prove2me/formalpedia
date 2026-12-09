-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t10_top_distance_eig_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:47:58.783882+00:00
-- url     : https://prove2.me/submissions/cc2af7ab-ff6b-4f09-8546-848e8e1a7ee2

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution (s t : Nat) :
    2 * gqOrder s t - 2 - gqDeg s t = gqTopDistDiag s t := by
  unfold gqOrder gqDeg gqTopDistDiag
  have h1 : (s + 1) * (s * t + 1) = s * s * t + s * t + s + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, ← Nat.mul_assoc]; omega
  have h2 : s * (t + 1) = s * t + s := by rw [Nat.mul_add, Nat.mul_one]
  have h3 : 2 * s * s * t = 2 * (s * s * t) := by
    rw [Nat.mul_assoc 2 s s, Nat.mul_assoc 2 (s * s) t]
  rw [h1, h2, h3, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
