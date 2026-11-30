-- Prove2me | solution 1 for WilliamsonShmoys.planar_simple_graph_edge_count_upper_bound_f15616f1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T23:03:09.917393+00:00
-- url     : https://prove2.me/submissions/5aa917fd-7209-474f-a415-b4725ed53992
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_4f.hex_2e.Thm_WilliamsonShmoys_planar_drawing_connected_augmentation__p2m_eaa8e65f_484e_4122_a273_e383810a3b15_a2
import Theorems.hex_fa.hex_cd.Thm_WilliamsonShmoys_connected_planar_simple_graph_edge_count_upper_bound__p2m_eaa8e65f_484e_4122_a273_e383810a3b15_a2

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hCard : 3 <= Fintype.card V) :
    H.edgeSet.ncard + 6 <= 3 * Fintype.card V := by
  obtain ⟨G, _hHG, hConnected, hDrawing, hEdges⟩ :=
    WilliamsonShmoys.planar_drawing_connected_augmentation__p2m_eaa8e65f_484e_4122_a273_e383810a3b15_a2 H hH
  have hBound :=
    WilliamsonShmoys.connected_planar_simple_graph_edge_count_upper_bound__p2m_eaa8e65f_484e_4122_a273_e383810a3b15_a2
      G hDrawing hConnected hCard
  omega