-- Prove2me | solution 1 for Mata2024.Bridges.strictBelowAgreeBeforeCutoff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:36:13.572983+00:00
-- url     : https://prove2.me/submissions/daff0333-4066-4e1d-a149-81392f9f2bfe

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (s : WithTop ℝ≥0) (a : ℝ)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < s → Y t=Z t)
    (hs : Mata2024.strictBelow (fun t (_ : Unit) => Y t) a () < s ∨ s=⊤) :
    Mata2024.strictBelow (fun t (_ : Unit) => Z t) a () =
      Mata2024.strictBelow (fun t (_ : Unit) => Y t) a () := by
  unfold Mata2024.strictBelow
  rcases hs with hs | rfl
  · set A : Set (WithTop ℝ≥0) := {t | ∃ s : ℝ≥0, Y s < a ∧ t = (s : WithTop ℝ≥0)} with hA
    set B : Set (WithTop ℝ≥0) := {t | ∃ s : ℝ≥0, Z s < a ∧ t = (s : WithTop ℝ≥0)} with hB
    obtain ⟨a0, ha0, ha0s⟩ := sInf_lt_iff.mp hs
    obtain ⟨r0, hr0, rfl⟩ := ha0
    have hb0 : (r0 : WithTop ℝ≥0) ∈ B := ⟨r0, by rw [← h r0 ha0s]; exact hr0, rfl⟩
    apply le_antisymm
    · apply le_sInf
      intro x ⟨r, hr, hx⟩
      by_cases hrs : (r : WithTop ℝ≥0) < s
      · exact sInf_le ⟨r, by rw [← h r hrs]; exact hr, hx⟩
      · exact (sInf_le hb0).trans (by rw [hx]; exact (ha0s.trans_le (not_lt.mp hrs)).le)
    · apply le_sInf
      intro x ⟨r, hr, hx⟩
      by_cases hrs : (r : WithTop ℝ≥0) < s
      · exact sInf_le ⟨r, by rw [h r hrs]; exact hr, hx⟩
      · exact hs.le.trans (by rw [hx]; exact not_lt.mp hrs)
  · have : ∀ t : ℝ≥0, Y t = Z t := fun t => h t (WithTop.coe_lt_top t)
    simp only [this]
