-- Prove2me | solution 1 for SquareMaximality.Dual.unitSquareNECornerVertex_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:18:11.79716+00:00
-- url     : https://prove2.me/submissions/cbb1027a-1383-45d5-9c48-e9a8cace0e4f

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    coord (unitSquareNECornerVertex h) = (z.1 + 1, z.2 + 1) :=
  Classical.choose_spec (ContainsUnitSquare.exists_vertex_of_corner
    (w := (z.1 + 1, z.2 + 1)) h
      ⟨by omega, by omega, by omega, by omega⟩)
end SquareMaximality.Dual
