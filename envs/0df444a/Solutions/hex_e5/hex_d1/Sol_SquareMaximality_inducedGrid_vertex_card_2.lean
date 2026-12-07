-- Prove2me | solution 2 for SquareMaximality.inducedGrid_vertex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:51:24.276482+00:00
-- url     : https://prove2.me/submissions/5b27e143-0825-4c20-80a2-47922e958a11

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution (S : Finset Point) :
    Fintype.card {p : Point // p ∈ S} = S.card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
