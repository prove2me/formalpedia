-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_6_upper_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:35.001503+00:00
-- url     : https://prove2.me/submissions/bdcdfdd5-cf68-4011-b114-87751f19c5f1

import Mathlib

theorem solution {X : Type} (WE : ℝ → Set X) (G : X → ℝ) (B : ℝ)
    (hne : ∀ l, 0 ≤ l → (WE l).Nonempty)
    (hclosedUp : IsClosed {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x})
    (hclosedDown : IsClosed {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, G x ≤ B})
    (hbdd : BddAbove {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x})
    (hpos : 0 < sSup ({l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∪ {0})) :
    sSup ({l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∪ {0}) ∈
        {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∧
      Set.Ioi (sSup ({l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∪ {0})) ⊆
        {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, G x ≤ B} ∧
      ∃ z ∈ WE (sSup ({l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∪ {0})), G z ≤ B := by
  set S := {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} with hS
  set T := {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, G x ≤ B} with hT
  set lhi := sSup (S ∪ {0}) with hlhi
  have hbdd' : BddAbove (S ∪ {0}) := hbdd.union (bddAbove_singleton)
  have hmem : lhi ∈ S ∪ {0} :=
    (hclosedUp.union isClosed_singleton).csSup_mem ⟨0, Or.inr rfl⟩ hbdd'
  have hmemS : lhi ∈ S := by
    rcases hmem with h | h
    · exact h
    · exact absurd (Set.mem_singleton_iff.mp h) hpos.ne'
  have hsub : Set.Ioi lhi ⊆ T := by
    intro l hl
    have hl0 : 0 ≤ l := hpos.le.trans (le_of_lt hl)
    obtain ⟨x, hx⟩ := hne l hl0
    refine ⟨hl0, x, hx, ?_⟩
    by_contra h
    push Not at h
    have hlS : l ∈ S ∪ {0} := Or.inl ⟨hl0, x, hx, h.le⟩
    have := le_csSup hbdd' hlS
    exact absurd hl (not_lt.mpr this)
  refine ⟨hmemS, hsub, ?_⟩
  have hcl : closure (Set.Ioi lhi) ⊆ T := closure_minimal hsub hclosedDown
  rw [closure_Ioi] at hcl
  obtain ⟨-, z, hz, hzB⟩ := hcl (Set.mem_Ici.mpr le_rfl)
  exact ⟨z, hz, hzB⟩
