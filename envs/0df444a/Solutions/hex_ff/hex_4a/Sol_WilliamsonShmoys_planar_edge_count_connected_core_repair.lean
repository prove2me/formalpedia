-- Prove2me | solution 1 for WilliamsonShmoys.planar_edge_count_connected_core_repair
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T05:04:22.370786+00:00
-- url     : https://prove2.me/submissions/68ad8ea8-84bf-4926-95e3-3631d608dd4f

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_90.hex_18.Thm_WilliamsonShmoys_planar_drawing_face_count_data

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hconn : G.Connected)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    G.edgeSet.ncard <= 3 * Fintype.card V - 6 := by
  obtain ⟨f, hEuler, hIncidence⟩ :=
    WilliamsonShmoys.planar_drawing_face_count_data G hV hconn hG
  omega