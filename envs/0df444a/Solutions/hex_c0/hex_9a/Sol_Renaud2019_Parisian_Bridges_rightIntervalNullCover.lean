-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.rightIntervalNullCover
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:41.992362+00:00
-- url     : https://prove2.me/submissions/df07b924-1ca1-4083-bb25-5a95112ec8e1

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Real.Archimedean

open MeasureTheory Set

theorem solution (μ : Measure ℝ) (S : Set ℝ)
    (h : ∀ t ∈ S, ∃ u : ℝ, t < u ∧ μ (Icc t u) = 0) : μ S = 0 := by
  classical
  let A (r : ℝ) := {t | t < r ∧ μ (Icc t r) = 0}
  have hA (r : ℝ) : μ (A r) = 0 := by
    let B (q : ℚ) : Set ℝ := if μ (Icc (q : ℝ) r) = 0 then Icc (q : ℝ) r else ∅
    have hB (q : ℚ) : μ (B q) = 0 := by
      by_cases h : μ (Icc (q : ℝ) r) = 0 <;> simp [B, h]
    let E := {t ∈ A r | ∀ w ∈ A r, t ≤ w}
    have hE : μ E = 0 := by
      by_cases hn : E.Nonempty
      · obtain ⟨x,hx⟩ := hn
        have hsub : E ⊆ Icc x r := by
          intro y hy
          exact ⟨hx.2 y hy.1, hy.1.1.le⟩
        exact measure_mono_null hsub hx.1.2
      · simp [(not_nonempty_iff_eq_empty.mp hn)]
    have hsub : A r ⊆ E ∪ ⋃ q, B q := by
      intro t ht
      by_cases hm : ∀ w ∈ A r, t ≤ w
      · exact Or.inl ⟨ht,hm⟩
      · push_neg at hm
        obtain ⟨w,hw,hwt⟩ := hm
        obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hwt
        have he : μ (Icc (q : ℝ) r) = 0 :=
          measure_mono_null (Icc_subset_Icc_left hq₁.le) hw.2
        exact Or.inr (mem_iUnion.mpr ⟨q, by simp [B, he, hq₂.le, ht.1.le]⟩)
    exact measure_mono_null hsub (measure_union_null hE (measure_iUnion_null hB))
  have hs : S ⊆ ⋃ q : ℚ, A (q : ℝ) := by
    intro t ht
    obtain ⟨u, htu, hu⟩ := h t ht
    obtain ⟨q,hqt,hqu⟩ := exists_rat_btwn htu
    exact mem_iUnion.mpr ⟨q,hqt,measure_mono_null (Icc_subset_Icc_right hqu.le) hu⟩
  exact measure_mono_null hs (measure_iUnion_null (fun q => hA q))
