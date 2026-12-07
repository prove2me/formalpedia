-- Prove2me | solution 2 for SquareMaximality.inducedGrid_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:08:39.104681+00:00
-- url     : https://prove2.me/submissions/2814aef3-591a-4fe7-be31-3589f3340f8b

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution {S : Finset Point} (p q : {x : Point // x ∈ S}) :
    (inducedGrid S).Adj p q ↔ manhattanDist p.1 q.1 = 1 := by 
  exact Iff.rfl
