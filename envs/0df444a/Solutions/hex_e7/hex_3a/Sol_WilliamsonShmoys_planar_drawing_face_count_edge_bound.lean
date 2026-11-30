-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_face_count_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T02:01:07.510261+00:00
-- url     : https://prove2.me/submissions/c42b26f9-ebe5-4d33-91b4-403f384a7662

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_39.hex_1d.Thm_WilliamsonShmoys_planar_drawing_maximal_extension_for_edge_bound
import Theorems.hex_e3.hex_d4.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_count_for_edge_bound
set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hcard : 3 <= Fintype.card V) :
    G.edgeSet.ncard + 6 <= 3 * Fintype.card V := by
  obtain ⟨H, hGH, hHdraw, hmax, hGcard⟩ :=
    WilliamsonShmoys.planar_drawing_maximal_extension_for_edge_bound G hG hcard
  have hHedges :=
    WilliamsonShmoys.maximal_planar_drawing_edge_count_for_edge_bound H hHdraw hcard hmax
  omega