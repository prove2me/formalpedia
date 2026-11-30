-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.smallest_value_below_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:27.163167+00:00
-- url     : https://prove2.me/submissions/155c2b8b-0738-411f-8f11-05d5e7d5b783

import Theorems.hex_e5.hex_0c.Thm_ChenCapacityTerminals_Exact_Batch_recursion_step_one_oracle_call

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {r}) (U : ℝ) (hU : 0 < U)
    (z : ℕ) (hz : z ∉ G.vertices) :
    let B : Finset ℕ := (O ⟨enclosureNetwork G J U z, r, z⟩).shore.erase z
    let R : Network := ⟨insert r B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    -- the leaf answers: one oracle shore per surviving terminal t ∈ J ∩ B
    let X : ℕ → Finset ℕ := fun t => (O ⟨R, r, t⟩).shore
    -- if the cheapest leaf answer is below U, it is a minimum sink side for the smallest
    -- pair value over the whole group J
    ∀ t ∈ J ∩ B, (∀ s ∈ J ∩ B, cut G (X t) ≤ cut G (X s)) → cut G (X t) < U →
      PairSide G r t (X t) ∧ ∀ s ∈ J, ∀ W, PairSide G r s W → cut G (X t) ≤ cut G W := by
  intro B R X t ht hmin hlt
  obtain ⟨h1, -, h3⟩ :=
    ChenCapacityTerminals.Exact.Batch.recursion_step_one_oracle_call O hO G hG r hr J hJ U hU z hz
  refine ⟨(h3 t ht).2.1, fun s hs W hW => ?_⟩
  by_cases hsB : s ∈ B
  · have hsJB : s ∈ J ∩ B := mem_inter.2 ⟨hs, hsB⟩
    exact le_trans (hmin s hsJB) ((h3 s hsJB).2.2 W hW)
  · have := h1 s (mem_sdiff.2 ⟨hs, hsB⟩) W hW
    linarith
