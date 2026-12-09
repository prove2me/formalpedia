-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t11_bipartite_f2_plus_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:03:36.005683+00:00
-- url     : https://prove2.me/submissions/831ca364-dd18-4247-a375-43595845f34f

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution (n : Nat) (hn : n ≥ 4) :
    gp3BipartiteF2Bound n + 2 = 2 * n := by
  unfold gp3BipartiteF2Bound
  omega
