-- Prove2me | solution 1 for WilliamsonShmoys.drawable_graph_can_be_extended
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T02:12:57.12194+00:00
-- url     : https://prove2.me/submissions/2eeed4e9-4612-49b7-a260-45478e7a1829

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_fc.hex_48.Thm_WilliamsonShmoys_planar_edge_augmentation__p2m_c0d4ecaf_266f_445a_8f51_dc327adf9453_a1
open WilliamsonShmoys
set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hCard : 3 ≤ Fintype.card V)
    (hshort : G.edgeSet.ncard + 6 < 3 * Fintype.card V) :
    ∃ L : SimpleGraph V,
      G ≤ L ∧ L ≠ G ∧ WilliamsonShmoys.HasPlanarDrawingOn L := by
  first
  | exact (WilliamsonShmoys.planar_edge_augmentation__p2m_c0d4ecaf_266f_445a_8f51_dc327adf9453_a1 G hCard hG (by first | assumption | omega | positivity | norm_num | simp_all | linarith))
  | (intros; exact (WilliamsonShmoys.planar_edge_augmentation__p2m_c0d4ecaf_266f_445a_8f51_dc327adf9453_a1 G hCard hG (by first | assumption | omega | positivity | norm_num | simp_all | linarith)))
  | (apply WilliamsonShmoys.planar_edge_augmentation__p2m_c0d4ecaf_266f_445a_8f51_dc327adf9453_a1 <;> first | assumption | infer_instance)
