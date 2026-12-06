-- Prove2me | solution 2 for WilliamsonShmoys.maximal_planar_edge_count__p2m_63a2cd28_190d_474c_9b63_884183b5c0a6_a1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:45.297894+00:00
-- url     : https://prove2.me/submissions/752f20de-1876-4d5c-9801-7aa1d9c259f6

import Theorems.hex_1b.hex_8e.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_count_v2__p2m_44371095_5c9f_4251_8e40_79aa61922fda_a4
import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N)
    (hMax : ∀ K : SimpleGraph V,
      N.edgeSet ⊆ K.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn K →
      K.edgeSet = N.edgeSet)
    (hCard : 3 ≤ Fintype.card V) :
    N.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  exact (_root_.WilliamsonShmoys.maximal_planar_drawing_edge_count_v2__p2m_44371095_5c9f_4251_8e40_79aa61922fda_a4 N hN hCard hMax)
