-- Prove2me | solution 2 for WilliamsonShmoys.planar_graph_edge_count_upper_bound_dabb2cbe_7fe3_4213_96ba_204afbbd922b
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T03:57:49.355989+00:00
-- url     : https://prove2.me/submissions/9837db11-1a19-43b5-b18b-91f70cc52f38

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_25.hex_7d.Thm_WilliamsonShmoys_connected_planar_graph_edge_count_v2
import Theorems.hex_13.hex_52.Thm_WilliamsonShmoys_planar_drawing_connected_supergraph_v3

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (Y : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hY : WilliamsonShmoys.HasPlanarDrawingOn Y) :
    Y.edgeSet.ncard + 6 <= 3 * Fintype.card V := by
  obtain ⟨Z, hYZ, hmono, hconn, hdraw⟩ :=
    WilliamsonShmoys.planar_drawing_connected_supergraph_v3 Y hV hY
  have hbound :=
    WilliamsonShmoys.connected_planar_graph_edge_count_v2 Z hV hconn hdraw
  omega