-- Prove2me | solution 1 for DiestelGraphTheory.euler_formula
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T22:35:40.676252+00:00
-- url     : https://prove2.me/submissions/0759a860-0fe0-4d06-bf33-47c5beecbd3f

import Theorems.hex_ec.hex_d1.Thm_DiestelGraphTheory_plane_tree_edge_count
import Theorems.hex_b7.hex_fe.Thm_DiestelGraphTheory_plane_tree_one_face
import Theorems.hex_1e.hex_19.Thm_DiestelGraphTheory_plane_delete_cycle_edge

open DiestelGraphTheory

theorem solution (G : PlaneGraph) (hG : G.toSimpleGraph.Connected) :
    (Nat.card G.V : ℤ) - Nat.card G.E + Nat.card G.faces = 2 := by
  classical
  suffices aux : ∀ n (H : PlaneGraph), Nat.card H.E = n →
      H.toSimpleGraph.Connected →
      (Nat.card H.V : ℤ) - Nat.card H.E + Nat.card H.faces = 2 from
    aux (Nat.card G.E) G rfl hG
  intro n
  refine Nat.strongRecOn n ?_
  intro m ih H hm hH
  by_cases hT : H.toSimpleGraph.IsTree
  · have he := plane_tree_edge_count H hT
    have hf := plane_tree_one_face H hT
    omega
  · obtain ⟨K, hK, hv, _, he, hf⟩ := plane_delete_cycle_edge H hH hT
    have hlt : Nat.card K.E < m := by omega
    have hEuler := ih (Nat.card K.E) hlt K rfl hK
    rw [hv] at hEuler
    omega
