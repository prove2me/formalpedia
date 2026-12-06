-- Prove2me | solution 1 for WilliamsonShmoys.triangular_map_of_planar_maximal_edge_count__p2m_2101673b_57bc_4880_b328_955a83448419_a3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:38.978293+00:00
-- url     : https://prove2.me/submissions/5460918e-9b97-47f0-8251-c8ef94d9a39f

import Theorems.hex_07.hex_b0.Thm_WilliamsonShmoys_triangular_map_of_planar_maximal_edge_count__p2m_2101673b_57bc_4880_b328_955a83448419_a3__p2m_2101673b_57bc_4880_b328_955a83448419_a4
import Definitions.hex_6f.hex_5c.Def_WilliamsonShmoys_TriangularMap
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hconn : H.Connected)
    (hcount : H.edgeSet.ncard + 6 = 3 * Fintype.card V) :
    ∃ m : Nat, Nonempty (WilliamsonShmoys.TriangularMap H (Fin m)) := by
  exact (_root_.WilliamsonShmoys.triangular_map_of_planar_maximal_edge_count__p2m_2101673b_57bc_4880_b328_955a83448419_a3__p2m_2101673b_57bc_4880_b328_955a83448419_a4 H hH hV hconn hcount)
