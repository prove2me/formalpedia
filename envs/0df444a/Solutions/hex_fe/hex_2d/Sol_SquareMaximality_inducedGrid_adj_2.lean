-- Prove2me | solution 2 for SquareMaximality.inducedGrid_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:28:13.892324+00:00
-- url     : https://prove2.me/submissions/b6005ebe-6f89-40a8-8221-9d7c709ffce0

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution {S : Finset Point} (p q : {x : Point // x ∈ S}) :
    (inducedGrid S).Adj p q ↔ squareLattice.Adj p.1 q.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
