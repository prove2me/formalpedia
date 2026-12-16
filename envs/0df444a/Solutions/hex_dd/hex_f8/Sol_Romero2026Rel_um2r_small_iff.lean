-- Prove2me | solution 1 for Romero2026Rel.um2r_small_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:38:50.688638+00:00
-- url     : https://prove2.me/submissions/79d60304-82c4-49f6-8f24-d68b148f3be8

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib
namespace Romero2026Rel

open Set Filter Topology

theorem _root_.solution (n m : ℕ) (hm : m ≤ n) (G : SimpleGraph (Fin n)) :
    UniformlyMost2Rel n m G ↔
      G ∈ ConnClass n m ∧ ∀ H ∈ ConnClass n m, numShocks2 G ≤ numShocks2 H := by
  have rel : ∀ G ∈ ConnClass n m, ∀ p : ℝ, relΩ (shocks2 G) G p = p ^ numShocks2 G := by
    intro G hG p
    classical
    have hm' : G.edgeSet.ncard = m := hG.2
    unfold relΩ
    rw [Finset.sum_eq_single (∅ : Finset (Finset (Sym2 (Fin n))))]
    · have hc0 : (afterShocks G ∅).Connected := by
        unfold afterShocks; simpa using hG.1
      rw [if_pos hc0]; simp [numShocks2]
    · intro A hA hne
      rw [if_neg]
      intro hc
      obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hSm := Finset.mem_powerset.1 hA hS
      simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and] at hSm
      obtain ⟨e, f, he, hf, hef, _, hSeq⟩ := hSm
      have hcard := hc.card_vert_le_card_edgeSet_add_one
      have hV : Nat.card (Fin n) = n := by simp
      rw [hV, Nat.card_coe_set_eq] at hcard
      have hpair : ({e, f} : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        exacts [he, hf]
      have hsub : (afterShocks G A).edgeSet ⊆ G.edgeSet \ {e, f} := by
        unfold afterShocks
        rw [SimpleGraph.edgeSet_deleteEdges]
        intro x hx
        refine ⟨hx.1, fun hx2 => hx.2 ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx2
        first
          | (simp only [Finset.mem_coe, Finset.mem_biUnion, id]; exact ⟨S, hS, by rw [hSeq]; rcases hx2 with rfl | rfl <;> simp⟩)
          | (exact Finset.mem_coe.2 ((@Finset.mem_biUnion _ _ _ _ _ _).2 ⟨S, hS, by rw [hSeq]; rcases hx2 with rfl | rfl <;> simp⟩))
          | (convert Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, hS, by rw [hSeq]; rcases hx2 with rfl | rfl <;> simp⟩))
      have h1 : (afterShocks G A).edgeSet.ncard ≤ (G.edgeSet \ {e, f}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 : (G.edgeSet \ {e, f}).ncard = G.edgeSet.ncard - 2 := by
        rw [Set.ncard_sdiff hpair (Set.toFinite _), Set.ncard_pair hef]
      have h3 : 2 ≤ G.edgeSet.ncard := by
        rw [← Set.ncard_pair hef]; exact Set.ncard_le_ncard hpair (Set.toFinite _)
      omega
    · intro h; exact absurd (Finset.empty_mem_powerset _) h
  unfold UniformlyMost2Rel UniformlyMostRel
  constructor
  · rintro ⟨hG, hmax⟩
    refine ⟨hG, fun H hH => ?_⟩
    have := hmax (1/2) ⟨by norm_num, by norm_num⟩ H hH
    beta_reduce at this
    rw [rel H hH, rel G hG] at this
    exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 this
  · rintro ⟨hG, hmin⟩
    refine ⟨hG, fun p hp H hH => ?_⟩
    beta_reduce
    rw [rel H hH, rel G hG]
    exact pow_le_pow_of_le_one hp.1.le hp.2.le (hmin H hH)

end Romero2026Rel

