-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t01_adj_rank_null_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:55:08.588304+00:00
-- url     : https://prove2.me/submissions/d1018c42-0c1a-43f3-89d4-f544e3363534

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution (n : Nat) (hn : 1 ≤ n) :
    hadAdjRank n + hadAdjNull n = hadGraphOrder n := by
  unfold hadAdjRank hadAdjNull hadGraphOrder
  omega
