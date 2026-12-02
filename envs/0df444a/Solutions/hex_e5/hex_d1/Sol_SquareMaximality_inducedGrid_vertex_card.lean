-- Prove2me | solution 1 for SquareMaximality.inducedGrid_vertex_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:50.640218+00:00
-- url     : https://prove2.me/submissions/848ec573-a5f0-4788-a8ea-3a7912b208f9

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution (S : Finset Point) :
    Fintype.card {p : Point // p ∈ S} = S.card :=
  Fintype.card_coe S
end SquareMaximality
