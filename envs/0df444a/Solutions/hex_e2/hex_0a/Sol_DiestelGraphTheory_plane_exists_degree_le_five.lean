-- Prove2me | solution 1 for DiestelGraphTheory.plane_exists_degree_le_five
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:15:39.78886+00:00
-- url     : https://prove2.me/submissions/627c8be1-b888-4622-b818-f8b0dba1f49d

import Theorems.hex_b4.hex_38.Thm_DiestelGraphTheory_plane_abstract_edge_count
import Theorems.hex_d0.hex_ed.Thm_DiestelGraphTheory_plane_edges_le

open DiestelGraphTheory

private theorem six_degree_impossible (n e : Nat) (hn : 3 ≤ n) (he : e ≤ 3 * n - 6)
    (h : n * 6 ≤ 2 * e) : False := by omega

theorem solution (G : PlaneGraph) (hne : G.V.Nonempty) :
    ∃ v : G.V, Nat.card (G.toSimpleGraph.neighborSet v) ≤ 5 := by
  classical
  letI : Fintype G.V := G.V_finite.fintype
  let H := G.toSimpleGraph
  change ∃ v : G.V, Nat.card (H.neighborSet v) ≤ 5
  simp only [Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree]
  by_cases hn : 3 ≤ Nat.card G.V
  · have hBound := plane_edges_le G hn
    have hEdges : H.edgeFinset.card = Nat.card G.E := by
      rw [plane_abstract_edge_count]
      exact H.card_edgeSet.symm.trans Nat.card_eq_fintype_card.symm
    by_contra! hd
    have hs : (∑ v : G.V, (6 : ℕ)) ≤ ∑ v : G.V, H.degree v :=
      Finset.sum_le_sum (fun v _ => hd v)
    have hsNat : Nat.card G.V * 6 ≤ 2 * Nat.card G.E := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        H.sum_degrees_eq_twice_card_edges, hEdges] at hs
      rw [Nat.card_eq_fintype_card]
      exact hs
    exact six_degree_impossible _ _ hn hBound hsNat
  · obtain ⟨v, hv⟩ := hne
    have hlt := H.degree_lt_card_verts (⟨v, hv⟩ : G.V)
    rw [← Nat.card_eq_fintype_card] at hlt
    exact ⟨⟨v, hv⟩, by omega⟩
