-- Prove2me | solution 1 for DiestelGraphTheory.plane_edges_le
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:13:46.208281+00:00
-- url     : https://prove2.me/submissions/8447552c-cb98-4eb6-9fe4-06b3bcde8569

import Theorems.hex_b4.hex_38.Thm_DiestelGraphTheory_plane_abstract_edge_count
import Theorems.hex_f3.hex_7e.Thm_DiestelGraphTheory_plane_ordered_arcs
import Theorems.hex_2c.hex_f1.Thm_WilliamsonShmoys_planar_drawable_graph_edge_bound_from_arcs

open DiestelGraphTheory

theorem solution (G : PlaneGraph) (hn : 3 ≤ Nat.card G.V) :
    Nat.card G.E ≤ 3 * Nat.card G.V - 6 := by
  classical
  letI : Fintype G.V := G.V_finite.fintype
  let e := Fintype.equivFin G.V
  letI : LinearOrder G.V := LinearOrder.lift' e e.injective
  rw [plane_abstract_edge_count, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact WilliamsonShmoys.planar_drawable_graph_edge_bound_from_arcs _
    (by simpa only [Nat.card_eq_fintype_card] using hn) (plane_ordered_arcs G)
