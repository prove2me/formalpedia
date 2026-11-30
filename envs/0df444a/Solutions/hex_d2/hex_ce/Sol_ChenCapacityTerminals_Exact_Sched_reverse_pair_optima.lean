-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.reverse_pair_optima
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:51:24.962843+00:00
-- url     : https://prove2.me/submissions/598c0f15-60d7-4c61-b396-dcc9e2a8b440

import Theorems.hex_dc.hex_e7.Thm_ChenCapacityTerminals_Exact_reverse_cut_complement

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hG : G.Valid) (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) :
    -- reversal turns a sink side X into the source side V \ X, with the same value ...
    (∀ X ⊆ G.vertices, cut (reverseNetwork G) (G.vertices \ X) = cut G X) ∧
    -- ... so minimum s-t sinks of G correspond to minimum t-s sinks of the reversal
    (∀ X ⊆ G.vertices, OptimalPair G s t X ↔
      OptimalPair (reverseNetwork G) t s (G.vertices \ X)) := by
  have hrv : (reverseNetwork G).vertices = G.vertices := rfl
  have hval : ∀ X ⊆ G.vertices, cut (reverseNetwork G) (G.vertices \ X) = cut G X := by
    intro X hX
    rw [reverse_cut_complement G hG, Finset.sdiff_sdiff_eq_self hX]
  -- pair sides correspond under complement
  have hside : ∀ X ⊆ G.vertices, PairSide G s t X ↔
      PairSide (reverseNetwork G) t s (G.vertices \ X) := by
    intro X hX
    constructor
    · rintro ⟨⟨-, -, hsX⟩, htX⟩
      exact ⟨⟨by rw [hrv]; exact sdiff_subset, ⟨s, mem_sdiff.mpr ⟨hs, hsX⟩⟩,
        fun h => (mem_sdiff.mp h).2 htX⟩, mem_sdiff.mpr ⟨hs, hsX⟩⟩
    · rintro ⟨⟨-, -, htX⟩, hsX⟩
      have htX' : t ∈ X := by
        by_contra h; exact htX (mem_sdiff.mpr ⟨ht, h⟩)
      exact ⟨⟨hX, ⟨t, htX'⟩, fun h => (mem_sdiff.mp hsX).2 h⟩, htX'⟩
  refine ⟨hval, ?_⟩
  intro X hX
  constructor
  · rintro ⟨hXp, hXmin⟩
    refine ⟨(hside X hX).mp hXp, fun Y hY => ?_⟩
    have hYV : Y ⊆ G.vertices := hrv ▸ hY.1.1
    have hY' : PairSide (reverseNetwork G) t s (G.vertices \ (G.vertices \ Y)) := by
      rwa [Finset.sdiff_sdiff_eq_self hYV]
    have h1 := hXmin _ ((hside _ sdiff_subset).mpr hY')
    rw [hval X hX, reverse_cut_complement G hG Y]
    exact h1
  · rintro ⟨hXp, hXmin⟩
    refine ⟨(hside X hX).mpr hXp, fun Y hY => ?_⟩
    have hYV : Y ⊆ G.vertices := hY.1.1
    have h1 := hXmin _ ((hside Y hYV).mp hY)
    rwa [hval X hX, hval Y hYV] at h1
