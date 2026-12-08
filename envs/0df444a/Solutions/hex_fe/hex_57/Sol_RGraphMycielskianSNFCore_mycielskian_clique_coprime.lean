-- Prove2me | solution 1 for RGraphMycielskianSNFCore.mycielskian_clique_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:51:24.857718+00:00
-- url     : https://prove2.me/submissions/455cc4db-200a-4d8c-b100-8522af2d402e

import Theorems.hex_6f.hex_3b.Thm_RGraphMycielskianSNFCore_coprime_ak_plus_one_k

open RGraphMycielskianSNFCore

theorem solution (n : Nat) (hn : 1 <= n) :
    Nat.gcd (n - 1) n = 1 := by
  have h : n = (n - 1) + 1 := by omega
  rw [h, Nat.gcd_comm]
  have h2 := coprime_ak_plus_one_k 1 (n - 1)
  rw [Nat.one_mul] at h2
  exact h2
