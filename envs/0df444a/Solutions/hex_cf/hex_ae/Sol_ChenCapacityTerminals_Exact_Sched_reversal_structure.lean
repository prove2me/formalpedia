-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.reversal_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:37:48.485134+00:00
-- url     : https://prove2.me/submissions/79c05916-24f8-4b43-8bc4-18506cdd8e8a

import Theorems.hex_dc.hex_e7.Thm_ChenCapacityTerminals_Exact_reverse_cut_complement

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) :
    -- reversing twice gives back the same arc records in the same order
    reverseNetwork (reverseNetwork G) = G ∧
    -- reversal preserves validity, size and normalized size
    ((reverseNetwork G).Valid ↔ G.Valid) ∧
    (reverseNetwork G).size = G.size ∧
    (∀ n M : ℕ, normalizedSize n M (reverseNetwork G) = normalizedSize n M G) ∧
    -- complementation is a bijection between global minimum cuts of G^rev and of G
    (G.Valid → ∀ X ⊆ G.vertices,
      (OptimalGlobal (reverseNetwork G) X ↔ OptimalGlobal G (G.vertices \ X))) := by
  have hinv : reverseNetwork (reverseNetwork G) = G := by
    obtain ⟨V, A⟩ := G
    simp only [reverseNetwork, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id A]
    apply List.map_congr_left
    intro e _
    rfl
  have hval : (reverseNetwork G).Valid ↔ G.Valid := by
    constructor
    · intro h e he
      have := h ⟨e.head, e.tail, e.capacity⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
      exact ⟨this.2.1, this.1, this.2.2⟩
    · intro h e he
      simp only [reverseNetwork, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact ⟨(h e' he').2.1, (h e' he').1, (h e' he').2.2⟩
  have hsize : (reverseNetwork G).size = G.size := by
    simp [reverseNetwork, Network.size]
  have hns : ∀ n M : ℕ, normalizedSize n M (reverseNetwork G) = normalizedSize n M G := by
    intro n M; simp [normalizedSize, reverseNetwork]
  refine ⟨hinv, hval, hsize, hns, ?_⟩
  intro hV X hX
  have hcut := reverse_cut_complement G hV
  have hRV : (reverseNetwork G).vertices = G.vertices := rfl
  -- global sides correspond under complementation
  have hside : ∀ Y ⊆ G.vertices, GlobalSide (reverseNetwork G) Y ↔ GlobalSide G (G.vertices \ Y) := by
    intro Y hY
    unfold GlobalSide
    rw [hRV]
    constructor
    · rintro ⟨-, hne, hneV⟩
      refine ⟨sdiff_subset, ?_, ?_⟩
      · by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
        exact hneV (Finset.Subset.antisymm hY h)
      · intro h
        obtain ⟨y, hy⟩ := hne
        have : y ∈ G.vertices \ Y := by rw [h]; exact hY hy
        exact (mem_sdiff.1 this).2 hy
    · rintro ⟨-, hne, hneV⟩
      refine ⟨hY, ?_, ?_⟩
      · by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        exact hneV (by rw [h, sdiff_empty])
      · intro h
        obtain ⟨y, hy⟩ := hne
        rw [h] at hy
        simp at hy
  unfold OptimalGlobal
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hside X hX).1 h1, fun Y hY => ?_⟩
    have hYV : Y ⊆ G.vertices := hY.1
    have hY' : GlobalSide (reverseNetwork G) (G.vertices \ Y) := by
      rw [hside _ sdiff_subset, Finset.sdiff_sdiff_eq_self hYV]; exact hY
    have := h2 _ hY'
    rwa [hcut, hcut, Finset.sdiff_sdiff_eq_self hYV] at this
  · rintro ⟨h1, h2⟩
    refine ⟨(hside X hX).2 h1, fun Y hY => ?_⟩
    have hYV : Y ⊆ G.vertices := by have := hY.1; rwa [hRV] at this
    rw [hcut, hcut]
    exact h2 _ ((hside Y hYV).1 hY)
