-- Prove2me | solution 1 for WilliamsonShmoys.planar_completion_three_edges
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T01:13:48.837394+00:00
-- url     : https://prove2.me/submissions/adb4f2fd-5aed-4be4-99fe-05f7339c20db

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_5e.hex_a1.Thm_WilliamsonShmoys_planar_drawing_maximal_extension_repair_d02dec5c
import Theorems.hex_5e.hex_e2.Thm_WilliamsonShmoys_edge_count_of_maximal_planar_drawing_repair_d02dec5c

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hNplanar : HasPlanarDrawingOn N)
    (hV : 3 <= Fintype.card V) :
    Exists fun K : SimpleGraph V =>
      N <= K /\ HasPlanarDrawingOn K /\
        K.edgeSet.ncard = 3 * Fintype.card V - 6 := by
  obtain ⟨K, hNK, hKplanar, hKmax⟩ :=
    WilliamsonShmoys.planar_drawing_maximal_extension_repair_d02dec5c N hNplanar
  exact ⟨K, hNK, hKplanar,
    WilliamsonShmoys.edge_count_of_maximal_planar_drawing_repair_d02dec5c
      K hKplanar hV hKmax⟩