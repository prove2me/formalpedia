-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_4_failure_cover
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T19:56:44.10052+00:00
-- url     : https://prove2.me/submissions/33f9eecf-cdd8-4d98-a658-96699a62bbf9

import Mathlib
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers
import Definitions.hex_f0.hex_6f.Def_MultiAccessLogspace_Halting_HyporulerEvents
import Theorems.hex_7f.hex_ab.Thm_MultiAccessLogspace_Halting_lemma_3_3

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MultiAccessLogspace.Halting

namespace FailureCoverAux

/-- One-indexed entries of `List.ofFn a`. -/
theorem entry_ofFn {N : ℕ} (a : Fin N → ℕ) (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ N) :
    entry (List.ofFn a) m = a ⟨m - 1, by omega⟩ := by
  unfold entry
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [show m - 1 < N by omega]

/-- Every index counted by `lastGreater h j` lies below `j`, so `lastGreater h j < j` for `j ≥ 1`. -/
theorem lastGreater_lt (h : List ℕ) (j : ℕ) (hj : 1 ≤ j) : lastGreater h j < j := by
  unfold lastGreater
  have : ((Finset.Icc 1 j).filter fun i => entry h j < entry h i).sup id ≤ j - 1 := by
    apply Finset.sup_le
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    have hne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hi.2
    simp only [id]
    omega
  omega

/-- Any index in `[j]` carrying a value greater than `h_j` is at most `lastGreater h j`. -/
theorem le_lastGreater (h : List ℕ) (j i : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hgt : entry h j < entry h i) : i ≤ lastGreater h j := by
  unfold lastGreater
  have hmem : i ∈ (Finset.Icc 1 j).filter fun i => entry h j < entry h i := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hi1, hij⟩, hgt⟩
  exact Finset.le_sup (f := id) hmem

end FailureCoverAux

open FailureCoverAux in
theorem solution {Ω : Type*} (d b N : ℕ) (hb : 1 ≤ b)
    (H : Fin N → Ω → ℕ∞) :
    {ω | ¬ IsHyporulerENat b d (List.ofFn fun i => H i ω)} ⊆
      (⋃ i, {ω | ¬ InRangeENat d (H i ω)}) ∪
        (⋃ j, {ω | HasRepeatedBeforeGreater b d H j ω}) := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
  by_contra hcon
  push Not at hcon
  obtain ⟨hrange, hrep⟩ := hcon
  -- All entries are natural numbers in `[d]`.
  choose a ha1 had haeq using fun i => hrange i
  apply hω
  refine ⟨List.ofFn a, ?_, ?_⟩
  · rw [List.map_ofFn]
    congr 1
    funext i
    exact haeq i
  -- Reduce to Condition 2 of Lemma 3.3.
  have hd : ∀ x ∈ List.ofFn a, 1 ≤ x ∧ x ≤ d := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨ha1 i, had i⟩
  rw [lemma_3_3 d b hb (List.ofFn a) hd]
  intro j hj
  rw [List.length_ofFn, Finset.mem_Icc] at hj
  obtain ⟨hj1, hjN⟩ := hj
  set l := List.ofFn a with hl
  set g := lastGreater l j with hg
  have hgj : g < j := lastGreater_lt l j hj1
  by_contra hcard
  push Not at hcard
  -- The coordinate `j` (one-indexed) is `j' = j - 1` (zero-indexed).
  set j' : Fin N := ⟨j - 1, by omega⟩ with hj'
  set k : Fin N := ⟨g, by omega⟩ with hk
  apply hrep j'
  refine ⟨a j', ha1 j', had j', haeq j', k, ?_, ?_, ?_⟩
  · show g ≤ j - 1
    omega
  · -- Count: the one-indexed occurrences in `[g+1, j]` inject into zero-indexed ones in `[k, j']`.
    have hsub : ((Finset.Icc (g + 1) j).filter fun m => entry l m = entry l j) ⊆
        ((Finset.Icc k j').filter fun i => H i ω = ((a j' : ℕ) : ℕ∞)).image
          (fun i : Fin N => i.val + 1) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hm2⟩, hme⟩ := hm
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨m - 1, by omega⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · show g ≤ m - 1
        omega
      · show m - 1 ≤ j - 1
        omega
      · rw [haeq]
        have e1 := entry_ofFn a m (by omega) (by omega)
        have e2 := entry_ofFn a j hj1 hjN
        rw [← hl] at e1 e2
        rw [e1, e2] at hme
        exact_mod_cast hme
      · show m - 1 + 1 = m
        omega
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  · -- No value in `[k, j']` exceeds `h_j`, by maximality of `lastGreater`.
    intro i hi hlt
    simp only [Finset.mem_Icc] at hi
    have hi1 : g ≤ i.val := hi.1
    have hi2 : i.val ≤ j - 1 := hi.2
    rw [haeq] at hlt
    have hlt' : a j' < a i := by exact_mod_cast hlt
    have e1 := entry_ofFn a (i.val + 1) (by omega) (by omega)
    have e2 := entry_ofFn a j hj1 hjN
    rw [← hl] at e1 e2
    have hle := le_lastGreater l j (i.val + 1) (by omega) (by omega) (by
      rw [e1, e2]
      simpa using hlt')
    omega
