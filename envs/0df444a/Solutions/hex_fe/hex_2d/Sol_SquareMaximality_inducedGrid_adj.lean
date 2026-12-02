-- Prove2me | solution 1 for SquareMaximality.inducedGrid_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:57.698181+00:00
-- url     : https://prove2.me/submissions/bf8425a2-661a-4f01-b2f9-e7c42e1f6203

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution {S : Finset Point} (p q : {x : Point // x ∈ S}) :
    (inducedGrid S).Adj p q ↔ squareLattice.Adj p.1 q.1 :=
  Iff.rfl
end SquareMaximality
