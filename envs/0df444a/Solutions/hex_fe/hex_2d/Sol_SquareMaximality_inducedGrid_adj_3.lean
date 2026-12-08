-- Prove2me | solution 3 for SquareMaximality.inducedGrid_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:30:19.894502+00:00
-- url     : https://prove2.me/submissions/bcf443f8-6dcd-4668-81f5-1ecfdaa164d8

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution {S : Finset Point} (p q : {x : Point // x ∈ S}) :
    (inducedGrid S).Adj p q ↔ squareLattice.Adj p.1 q.1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold inducedGrid; try unfold Adj; try unfold squareLattice.Adj; first | tauto | simp_all | grind | aesop)
