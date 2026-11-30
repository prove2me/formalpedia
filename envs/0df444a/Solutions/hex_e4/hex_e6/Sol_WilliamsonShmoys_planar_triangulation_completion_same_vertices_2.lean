-- Prove2me | solution 2 for WilliamsonShmoys.planar_triangulation_completion_same_vertices
-- status  : ACCEPTED   (prove)
-- author  : @Nihal
-- created : 2026-10-29T04:28:23.236995+00:00
-- url     : https://prove2.me/submissions/14617dfd-9f27-49cf-9161-bac7faaafdbd

import Theorems.hex_67.hex_4b.Thm_WilliamsonShmoys_planar_drawing_triangulation_supergraph_2eaf8c58_same_vertex

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V, H ≤ K ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      K.edgeSet.ncard = 3 * Fintype.card V - 6 :=
  WilliamsonShmoys.planar_drawing_triangulation_supergraph_2eaf8c58_same_vertex H hV hdraw
