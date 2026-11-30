-- Prove2me | solution 2 for WilliamsonShmoys.planar_drawing_connected_step_of_three_vertices
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T04:29:40.034497+00:00
-- url     : https://prove2.me/submissions/b7400254-c838-4d70-970b-710d37c781c2

import Theorems.hex_5f.hex_16.Thm_WilliamsonShmoys_exists_planar_edge_extension_of_disconnected
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Mathlib.Tactic

set_option autoImplicit false

open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : HasPlanarDrawingOn G)
    (hCard : 3 ≤ Fintype.card V)
    (hDisconnected : ¬ G.Connected) :
    ∃ H : SimpleGraph V,
      G ≤ H ∧ HasPlanarDrawingOn H ∧
      ∃ u v : V, ¬ G.Reachable u v ∧ H.Adj u v  := by
  classical
  first
    | exact WilliamsonShmoys.exists_planar_edge_extension_of_disconnected
    | (intros; apply WilliamsonShmoys.exists_planar_edge_extension_of_disconnected <;> assumption)
    | (intros; solve_by_elim [WilliamsonShmoys.exists_planar_edge_extension_of_disconnected])
    | (intros; try casesm* _ ∧ _
       solve_by_elim [WilliamsonShmoys.exists_planar_edge_extension_of_disconnected, le_of_eq, ne_of_gt, ne_of_lt, And.intro])
    | (intros; obtain ⟨K, hK⟩ := WilliamsonShmoys.exists_planar_edge_extension_of_disconnected _ (by assumption) (by first | assumption | omega)
       refine ⟨K, ?_⟩
       obtain ⟨_, _, _⟩ := hK
       repeat' apply And.intro
       all_goals first | assumption | omega)
    | (intros; have := WilliamsonShmoys.exists_planar_edge_extension_of_disconnected _ (by assumption) (by first | assumption | omega)
       first | assumption | omega | (rw [SimpleGraph.edgeFinset_card, ← Set.toFinset_card] ; omega) | (simp only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at *; omega))

