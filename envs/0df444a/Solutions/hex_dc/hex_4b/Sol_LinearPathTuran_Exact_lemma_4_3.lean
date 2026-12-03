-- Prove2me | solution 1 for LinearPathTuran.Exact.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:53:30.262268+00:00
-- url     : https://prove2.me/submissions/a16b368a-e57f-4491-8fa7-57ff2f883fd2

import Mathlib
import Definitions.hex_6e.hex_7c.Def_LinearPathTuran_Exact_DeltaSystem

open Finset LinearPathTuran.Exact

open Classical in
theorem solution (k : ℕ) {n : ℕ} (𝓕 : Finset (Finset (Fin n)))
    (hU : 𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k)
    (c : Finset (Fin n) → Fin n) (hc : ∀ F ∈ 𝓕, c F ∈ F) :
    (k - 1) * #𝓕 ≤ #(centreGraph 𝓕 c).edgeFinset * (n - 2).choose (k - 2) := by
  have hcard : ∀ F ∈ 𝓕, #F = k := fun F hF => (mem_powersetCard.1 (hU hF)).2
  set S := 𝓕.sigma (fun F => F.erase (c F)) with hS
  have hSc : #S = (k - 1) * #𝓕 := by
    rw [hS, card_sigma, sum_congr rfl (g := fun _ => k - 1), sum_const, smul_eq_mul, mul_comm]
    intro F hF
    rw [card_erase_of_mem (hc F hF), hcard F hF]
  rw [← hSc, mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := fun p => s(c p.1, p.2)) ?_ _ ?_
  · rintro ⟨F, y⟩ hp
    simp only [hS, mem_sigma, mem_erase] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => hp.2.1 h.symm, F, hp.1, Or.inl ⟨rfl, hp.2.2⟩⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hxy : x ≠ y := he.1
    calc #(S.filter fun p => s(c p.1, p.2) = s(x, y))
        ≤ #(powersetCard (k - 2) (univ \ {x, y})) := by
          refine card_le_card_of_injOn (fun p => p.1 \ {x, y}) ?_ ?_
          · rintro ⟨F, z⟩ hp
            simp only [coe_filter, Set.mem_ofPred_eq, hS, mem_sigma, mem_erase] at hp
            obtain ⟨⟨hF, hzc, hzF⟩, he'⟩ := hp
            have hsub : {x, y} ⊆ F := by
              intro w hw
              have : w ∈ s(c F, z) := by rw [he']; simpa using hw
              rcases Sym2.mem_iff.1 this with h | h
              · rw [h]; exact hc F hF
              · rw [h]; exact hzF
            rw [mem_coe, mem_powersetCard]
            refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
            rw [card_sdiff_of_subset hsub, hcard F hF, card_pair hxy]
          · rintro ⟨F, z⟩ hp ⟨G, w⟩ hq hFG
            simp only [coe_filter, Set.mem_ofPred_eq, hS, mem_sigma, mem_erase] at hp hq
            have hsub : ∀ H ∈ 𝓕, ∀ u, u ∈ H → s(c H, u) = s(x, y) → {x, y} ⊆ H := by
              intro H hH u hu he' w hw
              have : w ∈ s(c H, u) := by rw [he']; simpa using hw
              rcases Sym2.mem_iff.1 this with h | h
              · rw [h]; exact hc H hH
              · rw [h]; exact hu
            have h1 := hsub F hp.1.1 z hp.1.2.2 hp.2
            have h2 := hsub G hq.1.1 w hq.1.2.2 hq.2
            have hFG' : F = G := by
              simp only at hFG
              rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, hFG]
            subst hFG'
            have : z = w := Sym2.congr_right.1 (hp.2.trans hq.2.symm)
            subst this; rfl
      _ = (n - 2).choose (k - 2) := by
          rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_pair hxy]
