-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cor42.all_terminal_batch_selects_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:34:46.076429+00:00
-- url     : https://prove2.me/submissions/a123888d-fe8a-43d0-9d37-933543842569

import Theorems.hex_d3.hex_42.Thm_ChenCapacityTerminals_Exact_Batch_smallest_value_below_threshold

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (U : ℝ) (hU : 0 < U) :
    -- all nonroot vertices form the terminal list
    let J : Finset ℕ := G.vertices \ {r}
    let B : Finset ℕ := (O ⟨enclosureNetwork G J U (dummy G), r, dummy G⟩).shore.erase (dummy G)
    let R : Network := ⟨insert r B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    let X : ℕ → Finset ℕ := fun t => (O ⟨R, r, t⟩).shore
    -- if the cheapest reported leaf cut is below U, it is a rooted minimum cut of G
    ∀ t ∈ J ∩ B, (∀ s ∈ J ∩ B, cut G (X t) ≤ cut G (X s)) → cut G (X t) < U →
      OptimalRoot G r (X t) := by
  intro J B R X t ht hmin hlt
  have hdz : dummy G ∉ G.vertices := by
    intro h
    have := Finset.le_sup (f := id) h
    simp only [dummy, id] at this ⊢
    omega
  obtain ⟨hside, hle⟩ :=
    ChenCapacityTerminals.Exact.Batch.smallest_value_below_threshold O hO G hG r hr J subset_rfl U hU
      (dummy G) hdz t ht hmin hlt
  refine ⟨hside.1, fun Y hY => ?_⟩
  obtain ⟨hYV, ⟨s, hs⟩, hrY⟩ := hY
  have hsJ : s ∈ J := mem_sdiff.2 ⟨hYV hs, fun h => hrY (by rw [mem_singleton] at h; exact h ▸ hs)⟩
  exact hle s hsJ Y ⟨⟨hYV, ⟨s, hs⟩, hrY⟩, hs⟩
