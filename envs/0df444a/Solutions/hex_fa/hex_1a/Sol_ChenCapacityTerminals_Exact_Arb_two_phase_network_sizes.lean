-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.two_phase_network_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:55.095243+00:00
-- url     : https://prove2.me/submissions/b69f00cd-6a32-47bf-92ea-82c53cb71cde

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (V : Finset ℕ) (s z r : ℕ) (q K : ℝ) (hr : r ∉ V)
    (edges : List (ℕ × ℕ × ℕ × ℝ)) (shares : List (Arc × ℝ)) :
    -- the assignment (edge-vertex) network of the first phase
    let A : Network := ⟨insert s (insert z (V ∪ (edges.map fun e => e.1).toFinset)),
      (edges.flatMap fun e => [(⟨s, e.1, e.2.2.2⟩ : Arc), ⟨e.1, e.2.1, K⟩, ⟨e.1, e.2.2.1, K⟩]) ++
        V.toList.map fun v => (⟨v, z, q⟩ : Arc)⟩
    -- the directed network of the second phase
    let load : ℕ → ℝ := fun v => (shares.map fun e => (if e.1.tail = v then e.2 else 0) +
      (if e.1.head = v then e.1.capacity - e.2 else 0)).sum
    let D : Network := ⟨insert r V,
      (shares.map fun e => (⟨e.1.head, e.1.tail, e.2⟩ : Arc)) ++
      (shares.map fun e => (⟨e.1.tail, e.1.head, e.1.capacity - e.2⟩ : Arc)) ++
      (V.toList.map fun v => (⟨r, v, q - load v⟩ : Arc))⟩
    -- the assignment network has at most n + m + 2 vertices and exactly 3m + n arcs ...
    A.vertices.card ≤ V.card + edges.length + 2 ∧ A.arcs.length = 3 * edges.length + V.card ∧
    -- ... and the directed network has n + 1 vertices and 2m + n arcs
    D.vertices.card = V.card + 1 ∧ D.arcs.length = 2 * shares.length + V.card := by
  intro A load D
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [A]
    calc (insert s (insert z (V ∪ (edges.map fun e => e.1).toFinset))).card
        ≤ (insert z (V ∪ (edges.map fun e => e.1).toFinset)).card + 1 := card_insert_le _ _
      _ ≤ (V ∪ (edges.map fun e => e.1).toFinset).card + 1 + 1 := by
          have := card_insert_le z (V ∪ (edges.map fun e => e.1).toFinset); omega
      _ ≤ V.card + (edges.map fun e => e.1).toFinset.card + 2 := by
          have := card_union_le V (edges.map fun e => e.1).toFinset; omega
      _ ≤ V.card + edges.length + 2 := by
          have := List.toFinset_card_le (edges.map fun e => e.1)
          simp only [List.length_map] at this; omega
  · simp only [A, List.length_append, List.length_map, length_toList, List.length_flatMap,
      List.length_cons, List.length_nil]
    have : ∀ l : List (ℕ × ℕ × ℕ × ℝ), (l.map fun _ => 0 + 1 + 1 + 1).sum = 3 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  · simp only [D]; rw [card_insert_of_notMem hr]
  · simp only [D, List.length_append, List.length_map, length_toList]; ring
