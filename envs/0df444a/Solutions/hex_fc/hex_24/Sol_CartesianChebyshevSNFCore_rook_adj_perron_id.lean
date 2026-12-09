-- Prove2me | solution 1 for CartesianChebyshevSNFCore.rook_adj_perron_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:36:11.116777+00:00
-- url     : https://prove2.me/submissions/6c2d41ec-5dbc-4e9a-b1a8-b1a1d7a31d31

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (a b : Int) :
    (-2) * (b - 2) + a * (a + b - 4) = (a - 2) * (a + b - 2) := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_add]
  omega
