-- Prove2me | solution 1 for QuditBH.evenEdgeColor_lt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:22.876575+00:00
-- url     : https://prove2.me/submissions/2ae3240a-e4c2-4ff7-88d1-b78fd2e88e3e

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (K u v : Nat) (hK : 2 <= K) : evenEdgeColor K u v < K - 1 := by
  unfold evenEdgeColor
  split <;> exact Nat.mod_lt _ (by omega)
