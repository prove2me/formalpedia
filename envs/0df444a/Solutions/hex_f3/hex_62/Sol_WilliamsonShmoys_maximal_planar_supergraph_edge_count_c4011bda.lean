-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_supergraph_edge_count_c4011bda
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T13:19:09.234983+00:00
-- url     : https://prove2.me/submissions/2ad5840a-8294-4d7d-a8c3-21241bb508ea

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_48.hex_3f.Thm_WilliamsonShmoys_maximal_planar_face_decomposition_f3620a14

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V)
    (hT : WilliamsonShmoys.HasPlanarDrawingOn T)
    (hmax : ∀ S : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn S → T ≤ S → S ≤ T)
    (hCard : 3 ≤ Fintype.card V) :
    T.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  obtain ⟨f, hEuler, hIncidence⟩ :=
    WilliamsonShmoys.maximal_planar_face_decomposition_f3620a14
      T hT hmax hCard
  omega
