-- Prove2me | solution 1 for Mata2024.Bridges.upperKillClocksBeforeJump
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:50:40.054238+00:00
-- url     : https://prove2.me/submissions/e616376f-2b7b-4918-ba2b-95176f6744f6

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0→ℝ) (s : ℝ≥0) (hBefore : ∀ t<s,Y t=Z t) :
    let T := strictBelow (fun t (_ : Unit) => Y t) 0 ()
    let D := strictBelow (fun t (_ : Unit) => Z t) 0 ()
    min T (s:WithTop ℝ≥0)=min D (s:WithTop ℝ≥0) ∧
      ((s:WithTop ℝ≥0)≤T ↔ (s:WithTop ℝ≥0)≤D) := by
  intro T D
  have gen : ∀ (A : Set (WithTop ℝ≥0)),
      sInf (A ∪ {(s:WithTop ℝ≥0)}) = sInf ((A ∩ Iio (s:WithTop ℝ≥0)) ∪ {(s:WithTop ℝ≥0)}) := by
    intro A
    apply le_antisymm
    · apply sInf_le_sInf
      rintro x (⟨hx, _⟩ | hx)
      · exact Or.inl hx
      · exact Or.inr hx
    · apply le_sInf
      rintro x (hx | hx)
      · by_cases hxs : x < (s:WithTop ℝ≥0)
        · exact sInf_le (Or.inl ⟨hx, hxs⟩)
        · exact le_trans (sInf_le (Or.inr rfl)) (not_lt.mp hxs)
      · rw [mem_singleton_iff.mp hx]
        exact sInf_le (Or.inr rfl)
  have rep : ∀ (W : ℝ≥0 → ℝ), min (strictBelow (fun t (_ : Unit) => W t) 0 ()) (s:WithTop ℝ≥0)
      = sInf (({t : WithTop ℝ≥0 | ∃ r : ℝ≥0, r < s ∧ W r < 0 ∧ t = (r : WithTop ℝ≥0)}) ∪ {(s:WithTop ℝ≥0)}) := by
    intro W
    unfold strictBelow
    have hset : ({t : WithTop ℝ≥0 | ∃ r : ℝ≥0, W r < 0 ∧ t = (r : WithTop ℝ≥0)} ∩ Iio (s:WithTop ℝ≥0))
        = {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, r < s ∧ W r < 0 ∧ t = (r : WithTop ℝ≥0)} := by
      ext t
      simp only [mem_inter_iff, mem_setOf_eq, mem_Iio]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, hlt⟩
        exact ⟨r, by exact_mod_cast hlt, hr, rfl⟩
      · rintro ⟨r, hrs, hr, rfl⟩
        exact ⟨⟨r, hr, rfl⟩, by exact_mod_cast hrs⟩
    calc min (sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, W r < 0 ∧ t = (r : WithTop ℝ≥0)}) (s:WithTop ℝ≥0)
        = sInf ({t : WithTop ℝ≥0 | ∃ r : ℝ≥0, W r < 0 ∧ t = (r : WithTop ℝ≥0)} ∪ {(s:WithTop ℝ≥0)}) := by
          rw [sInf_union, sInf_singleton]
      _ = _ := by rw [gen, hset]
  have hmin : min T (s:WithTop ℝ≥0) = min D (s:WithTop ℝ≥0) := by
    show min (strictBelow (fun t (_ : Unit) => Y t) 0 ()) _ = min (strictBelow (fun t (_ : Unit) => Z t) 0 ()) _
    rw [rep Y, rep Z]
    have : {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, r < s ∧ Y r < 0 ∧ t = (r : WithTop ℝ≥0)}
        = {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, r < s ∧ Z r < 0 ∧ t = (r : WithTop ℝ≥0)} := by
      ext t
      simp only [mem_setOf_eq]
      constructor
      · rintro ⟨r, hrs, hr, rfl⟩
        exact ⟨r, hrs, by rw [← hBefore r hrs]; exact hr, rfl⟩
      · rintro ⟨r, hrs, hr, rfl⟩
        exact ⟨r, hrs, by rw [hBefore r hrs]; exact hr, rfl⟩
    rw [this]
  refine ⟨hmin, ?_⟩
  rw [← min_eq_right_iff, ← min_eq_right_iff, hmin]
