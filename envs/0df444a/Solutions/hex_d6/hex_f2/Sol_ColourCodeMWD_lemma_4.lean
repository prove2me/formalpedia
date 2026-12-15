-- Prove2me | solution 1 for ColourCodeMWD.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:04:19.06479+00:00
-- url     : https://prove2.me/submissions/b99b525c-7cc6-473f-8512-dedaab0557e4

import Mathlib
import Definitions.hex_e6.hex_ad.Def_ColourCodeMWD_CrossingSubgadget

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

def cand (r : Point) : Finset Triangle :=
  {(false, (r.1, r.2)), (false, (r.1 - 1, r.2)), (false, (r.1, r.2 - 1)),
   (true, (r.1 - 1, r.2)), (true, (r.1, r.2 - 1)), (true, (r.1 - 1, r.2 - 1))}

lemma mem_cand (r : Point) (t : Triangle) (h : r ∈ triangleVertices t) : t ∈ cand r := by
  obtain ⟨b, u, v⟩ := t
  obtain ⟨a, c⟩ := r
  cases b <;> simp only [triangleVertices, Bool.false_eq_true, if_false, if_true,
    Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h <;>
  simp only [cand, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Bool.false_eq_true, Bool.true_eq_false, true_and, and_true, false_and, and_false, false_or, or_false] <;> omega

lemma big :
    ∀ t1 ∈ cand (-1, -1), ∀ t2 ∈ cand (0, 0), ∀ t3 ∈ cand (1, 1),
      ({t1, t2, t3} : Finset Triangle).card = 3 ∧
      ¬ (∀ p ∈ syndromeBox, (Odd (incidenceCount ({t1, t2, t3} : Finset Triangle) p) ↔
          p ∈ crossingSubgadget)) := by
  decide +kernel

lemma inc_eq (E : Finset Triangle) (p : Point) (hp : p ∈ syndromeBox) :
    incidenceCount (E.filter (fun t => (triangleVertices t ∩ syndromeBox).Nonempty)) p
      = incidenceCount E p := by
  unfold incidenceCount
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro t _
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨p, Finset.mem_inter.mpr ⟨h, hp⟩⟩, h⟩

lemma synd_iff (E : Finset Triangle) (p : Point) :
    p ∈ syndromeOf E ↔ Odd (incidenceCount E p) := by
  unfold syndromeOf
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_biUnion]
    have : incidenceCount E p ≠ 0 := by rintro h0; rw [h0] at h; exact absurd h (by decide)
    unfold incidenceCount at this
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero this)
    rw [Finset.mem_filter] at ht
    exact ⟨t, ht.1, ht.2⟩

lemma red_tri (E : Finset Triangle) (r : Point) (hb : r ∈ syndromeBox) (hr : r ∈ syndromeOf E) :
    ∃ t ∈ E.filter (fun t => (triangleVertices t ∩ syndromeBox).Nonempty),
      r ∈ triangleVertices t := by
  rw [synd_iff, ← inc_eq E r hb] at hr
  have h0 : incidenceCount (E.filter (fun t => (triangleVertices t ∩ syndromeBox).Nonempty)) r ≠ 0 := by
    rintro h0; rw [h0] at hr; exact absurd hr (by decide)
  unfold incidenceCount at h0
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
  rw [Finset.mem_filter] at ht
  exact ⟨t, ht.1, ht.2⟩

end ColourCodeMWD

open ColourCodeMWD QECDecodingHardness.AllThree

theorem solution (E : Finset Triangle)
    (hE : ∀ p ∈ syndromeBox, p ∈ syndromeOf E ↔ p ∈ crossingSubgadget) :
    4 ≤ (E.filter (fun t => (triangleVertices t ∩ syndromeBox).Nonempty)).card := by
  by_contra hlt
  push_neg at hlt
  set F := E.filter (fun t => (triangleVertices t ∩ syndromeBox).Nonempty) with hF
  have h1 : ((-1 : ℤ), (-1 : ℤ)) ∈ syndromeBox := by decide
  have h2 : ((0 : ℤ), (0 : ℤ)) ∈ syndromeBox := by decide
  have h3 : ((1 : ℤ), (1 : ℤ)) ∈ syndromeBox := by decide
  obtain ⟨t1, ht1, hv1⟩ := red_tri E _ h1 ((hE _ h1).mpr (by decide))
  obtain ⟨t2, ht2, hv2⟩ := red_tri E _ h2 ((hE _ h2).mpr (by decide))
  obtain ⟨t3, ht3, hv3⟩ := red_tri E _ h3 ((hE _ h3).mpr (by decide))
  obtain ⟨hc, hn⟩ := big t1 (mem_cand _ _ hv1) t2 (mem_cand _ _ hv2) t3 (mem_cand _ _ hv3)
  have hsub : ({t1, t2, t3} : Finset Triangle) ⊆ F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : ({t1, t2, t3} : Finset Triangle) = F :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  apply hn
  intro p hp
  rw [heq, inc_eq E p hp, ← synd_iff]
  exact hE p hp
