-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.recursion_step_one_oracle_call
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:55:14.773548+00:00
-- url     : https://prove2.me/submissions/42327c51-6d4a-442c-a5d5-169a63037d7d

import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {r}) (U : ℝ) (hU : 0 < U)
    (z : ℕ) (hz : z ∉ G.vertices) :
    -- the region B found by one oracle call (Lemma 3.1) ...
    let B : Finset ℕ := (O ⟨enclosureNetwork G J U z, r, z⟩).shore.erase z
    -- ... and the restriction to B: arcs with head in B, other tails redirected to the root
    let R : Network := ⟨insert r B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    -- terminals outside B are certified to have value at least U ...
    (∀ t ∈ J \ B, ∀ X, PairSide G r t X → U ≤ cut G X) ∧
    -- ... every minimum r-t side of the restriction is one of G, for t ∈ J ∩ B ...
    (∀ t ∈ J ∩ B, ∀ Y, OptimalPair R r t Y → OptimalPair G r t Y) ∧
    -- ... so the recursive oracle query (R, r, t) is valid and answers the original pair exactly
    (∀ t ∈ J ∩ B, (⟨R, r, t⟩ : ExactQuery).Valid ∧ OptimalPair G r t (O ⟨R, r, t⟩).shore) := by
  intro B R
  obtain ⟨-, hB, h1, h2, -, -⟩ :=
    ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO G hG r hr J hJ U hU z hz (fun _ => 0)
  have hBV : B ⊆ G.vertices \ {r} := hB.1
  have hrB : r ∉ B := fun h => (mem_sdiff.1 (hBV h)).2 (mem_singleton_self r)
  have hcut : ∀ X ⊆ B, cut R X = cut G X := (redirect_restriction G r B (fun _ => 0) hG hrB).1
  have hRV : R.Valid := by
    intro e he
    simp only [R, List.mem_map, List.mem_filter] at he
    obtain ⟨e', ⟨he', hh⟩, rfl⟩ := he
    refine ⟨?_, mem_insert_of_mem (by simpa using hh), (hG e' he').2.2⟩
    dsimp only
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hside : ∀ Y, RootSide R r Y → Y ⊆ B := by
    rintro Y ⟨hYR, -, hrY⟩ y hy
    rcases mem_insert.1 (hYR hy) with h | h
    · exact absurd (h ▸ hy) hrY
    · exact h
  have part2 : ∀ t ∈ J ∩ B, ∀ Y, OptimalPair R r t Y → OptimalPair G r t Y := by
    intro t ht Y hY
    have hYB := hside Y hY.1.1
    obtain ⟨X, hXopt, hXB⟩ := h2 t ht
    have hXR : PairSide R r t X :=
      ⟨⟨hXB.trans (subset_insert _ _), hXopt.1.1.2.1, hXopt.1.1.2.2⟩, hXopt.1.2⟩
    refine ⟨⟨⟨fun y hy => (mem_sdiff.1 (hBV (hYB hy))).1, hY.1.1.2.1, hY.1.1.2.2⟩, hY.1.2⟩,
      fun W hW => ?_⟩
    have := hY.2 X hXR
    rw [hcut Y hYB, hcut X hXB] at this
    exact le_trans this (hXopt.2 W hW)
  refine ⟨h1, part2, fun t ht => ?_⟩
  have htB := (mem_inter.1 ht).2
  have hQ : (⟨R, r, t⟩ : ExactQuery).Valid :=
    ⟨hRV, mem_insert_self _ _, mem_insert_of_mem htB, fun h => hrB (by simp only at h; exact h ▸ htB)⟩
  exact ⟨hQ, part2 t ht _ (flowCutAnswer_optimal R r t _ _ (hO _ hQ).2)⟩
