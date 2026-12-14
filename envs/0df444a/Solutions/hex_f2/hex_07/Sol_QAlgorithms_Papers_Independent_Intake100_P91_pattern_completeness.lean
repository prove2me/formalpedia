-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P91.pattern_completeness
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:58.944893+00:00
-- url     : https://prove2.me/submissions/73ad2143-fab1-4305-a7a5-7daaecd98e35

import Definitions.hex_0c.hex_7f.Def_QAlgorithms_Papers_Independent_Intake100_P91

open QAlgorithms.Papers.Independent.Intake100.P91

private lemma edgeChanges {r s a R S b : ℕ} (h : QubitEdge r s a R S b) :
    ((R = r+1 ∧ S = s) ∨ (R = r ∧ S = s+1)) ∧ (b = a ∨ b = a+1) := by
  obtain ⟨_, _, k, τ, _, hk, step⟩ := h
  constructor
  · obtain ⟨hl, hu, top⟩ := (step 2 (by decide) le_rfl).2 hk
    have hR := top 1 le_rfl (by decide)
    have hS := top 2 (by decide) le_rfl
    rcases (show τ 2 = 1 ∨ τ 2 = 2 by omega) with ht | ht <;>
      simp [qubitGT, ht] at hR hS
    · exact Or.inl ⟨hR, hS⟩
    · exact Or.inr ⟨hR, hS⟩
  · have bottom := step 1 le_rfl (by decide)
    rcases lt_or_ge 1 k with hlt | hge
    · left
      simpa [qubitGT] using bottom.1 hlt 1 le_rfl le_rfl
    · right
      obtain ⟨hl, hu, inc⟩ := bottom.2 hge
      simpa [qubitGT, le_antisymm hu hl] using inc 1 le_rfl le_rfl

theorem solution (r s a R S b : ℕ) (h : QubitEdge r s a R S b) :
    ((s = 0 ∧ S = 0 ∧ R = r+1) ∨
     (s = 0 ∧ S = 1 ∧ R = r) ∨
     (0 < s ∧ S = s ∧ R = r+1) ∨
     (0 < s ∧ S = s+1 ∧ R = r)) ∧
    (b = a ∨ b = a+1) ∧
    (if S = s then 0 < (R : ℝ) - s else 0 < (R : ℝ) - S + 2) ∧
    qubitLouck r s a R S b = patternAmplitude r s a R S b := by
  obtain ⟨rows, lower⟩ := edgeChanges h
  obtain ⟨hsa, har⟩ := h.1
  refine ⟨by omega, lower, ?_, ?_⟩
  · obtain ⟨hSb, hbR⟩ := h.2.1
    have hsR : (S : ℝ) ≤ R := by exact_mod_cast hSb.trans hbR
    split
    · have lt : s < R := by omega
      exact sub_pos.mpr (by exact_mod_cast lt)
    · linarith
  · rify at hsa har
    have pair : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    have erase : ({1, 2} : Finset ℕ).erase 2 = {1} := by decide
    rcases rows with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases lower with rfl | rfl <;>
      norm_num [qubitLouck, patternAmplitude, louck, comparisonSign, pair, erase,
        partialHook, qubitGT] <;>
      rw [abs_div]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring_nf
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring_nf
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring_nf
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring_nf
