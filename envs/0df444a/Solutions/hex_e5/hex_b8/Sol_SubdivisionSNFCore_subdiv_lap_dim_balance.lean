-- Prove2me | solution 1 for SubdivisionSNFCore.subdiv_lap_dim_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T04:58:42.868539+00:00
-- url     : https://prove2.me/submissions/9a3d58a7-7d78-4ee5-8231-476096a7612c

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n m c k : Nat)
    (hk : k >= 2) (hc : c <= n) (hconn : n - c <= m) :
    (k - 2) * m + 2 * (n - c) + (m - (n - c)) + c = n + (k - 1) * m := by
  have hk2 : (k - 2) * m + m = (k - 1) * m := by
    calc (k - 2) * m + m
        = (k - 2) * m + 1 * m := by rw [Nat.one_mul]
      _ = (k - 2 + 1) * m := by rw [← Nat.add_mul]
      _ = (k - 1) * m := by congr 1; omega
  omega
