-- Prove2me | solution 1 for CartesianChebyshevSNFCore.path_collapse_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:35:08.819833+00:00
-- url     : https://prove2.me/submissions/0c9a0719-d15c-4180-bff8-e5a356dec05f

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (m n : Nat) (hm : 1 <= m) : (m - 1) * n + n = m * n := by
  have h1 : m = (m - 1) + 1 := by omega
  conv => rhs; rw [h1]
  rw [Nat.add_mul, Nat.one_mul]
