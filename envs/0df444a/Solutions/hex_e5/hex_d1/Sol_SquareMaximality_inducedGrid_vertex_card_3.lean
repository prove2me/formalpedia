-- Prove2me | solution 3 for SquareMaximality.inducedGrid_vertex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:19.816073+00:00
-- url     : https://prove2.me/submissions/ed5c1d96-5677-4014-b78d-ab397bd07504

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution (S : Finset Point) :
    Fintype.card {p : Point // p ∈ S} = S.card := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Point; try unfold S.card; first | rfl | omega | ring | norm_num | simp_all | grind)
