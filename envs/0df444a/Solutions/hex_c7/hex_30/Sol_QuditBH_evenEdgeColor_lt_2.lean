-- Prove2me | solution 2 for QuditBH.evenEdgeColor_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:01:21.028969+00:00
-- url     : https://prove2.me/submissions/4658bf27-5297-4e81-b9f7-2cb85543be20

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K u v : Nat) (hK : 2 <= K) : evenEdgeColor K u v < K - 1 := by
  unfold evenEdgeColor
  split
  · exact Nat.mod_lt _ (by omega)
  · exact Nat.mod_lt _ (by omega)
