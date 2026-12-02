-- Prove2me | solution 1 for SquareMaximality.inducedGrid_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:50.192467+00:00
-- url     : https://prove2.me/submissions/e5b6e07d-e051-40c1-828e-615d68fad87c

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution {S : Finset Point} (p q : {x : Point // x ∈ S}) :
    (inducedGrid S).Adj p q ↔ manhattanDist p.1 q.1 = 1 :=
  Iff.rfl
end SquareMaximality
