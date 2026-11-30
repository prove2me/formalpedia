-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_distance_clipping_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:32:05.598815+00:00
-- url     : https://prove2.me/submissions/3617bce1-6c1e-4b17-a00f-073c919ea3f0

import Mathlib
import Theorems.hex_af.hex_8c.Thm_FoundationsML_MultiClass_levy_distance_triangle_uniform_truncation

open MeasureTheory

namespace KPCLAux

lemma cdf_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone fun t => μ.real (Set.Iic t) :=
  fun a b h => measureReal_mono (Set.Iic_subset_Iic.2 h) (measure_ne_top _ _)

lemma cdf_01 (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    0 ≤ μ.real (Set.Iic t) ∧ μ.real (Set.Iic t) ≤ 1 :=
  ⟨measureReal_nonneg, by
    have := measureReal_mono (μ := μ) (Set.subset_univ (Set.Iic t)) (measure_ne_top _ _)
    rwa [probReal_univ] at this⟩

lemma clip_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M) (t : ℝ) :
    (μ.map (fun x => max (-M) (min M x))).real (Set.Iic t) =
      if t < -M then 0 else if t < M then μ.real (Set.Iic t) else 1 := by
  have hc : Measurable (fun x : ℝ => max (-M) (min M x)) := by fun_prop
  rw [Measure.real, Measure.map_apply hc measurableSet_Iic]
  split_ifs with h1 h2
  · have : (fun x : ℝ => max (-M) (min M x)) ⁻¹' Set.Iic t = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le h1 (le_max_left _ _)
    rw [this, measure_empty, ENNReal.toReal_zero]
  · have : (fun x : ℝ => max (-M) (min M x)) ⁻¹' Set.Iic t = Set.Iic t := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic]
      push Not at h1
      constructor
      · intro hx
        by_contra hxt; push Not at hxt
        have : min M x > t := lt_min h2 hxt
        exact absurd hx (not_le.2 (lt_of_lt_of_le this (le_max_right _ _)))
      · intro hx
        exact max_le h1 ((min_le_right _ _).trans hx)
    rw [this]; rfl
  · have : (fun x : ℝ => max (-M) (min M x)) ⁻¹' Set.Iic t = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      push Not at h1 h2
      exact max_le h1 ((min_le_left _ _).trans h2)
    rw [this, measure_univ, ENNReal.toReal_one]

end KPCLAux

open KPCLAux

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M) :
    (∀ t, (μ.map (fun x => max (-M) (min M x))).real (Set.Iic t) =
      if t < -M then 0 else if t < M then μ.real (Set.Iic t) else 1) ∧
    sInf {ε : ℝ | 0 < ε ∧ ∀ t,
      μ.real (Set.Iic t) ≤ (μ.map (fun x => max (-M) (min M x))).real (Set.Iic (t + ε)) + ε ∧
      (μ.map (fun x => max (-M) (min M x))).real (Set.Iic t) ≤ μ.real (Set.Iic (t + ε)) + ε}
      ≤ μ.real {x : ℝ | M ≤ |x|} := by
  have hc : Measurable (fun x : ℝ => max (-M) (min M x)) := by fun_prop
  have : IsProbabilityMeasure (μ.map (fun x => max (-M) (min M x))) :=
    Measure.isProbabilityMeasure_map hc.aemeasurable
  refine ⟨clip_cdf μ M hM, ?_⟩
  have hL := (FoundationsML.MultiClass.levy_distance_triangle_uniform_truncation).2.1
    (fun t => μ.real (Set.Iic t))
    (fun t => (μ.map (fun x => max (-M) (min M x))).real (Set.Iic t))
    ⟨cdf_mono μ, cdf_01 μ⟩ ⟨cdf_mono _, cdf_01 _⟩ (μ.real {x : ℝ | M ≤ |x|}) measureReal_nonneg
  apply hL
  intro t
  rw [clip_cdf μ M hM t]
  split_ifs with h1 h2
  · rw [sub_zero, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (fun x hx => by
      simp only [Set.mem_Iic] at hx
      simp only [Set.mem_setOf_eq]
      rw [le_abs]; right; linarith) (measure_ne_top _ _)
  · rw [sub_self, abs_zero]; exact measureReal_nonneg
  · push Not at h1 h2
    rw [abs_sub_comm, abs_of_nonneg (by linarith [(cdf_01 μ t).2])]
    have hcomp : 1 - μ.real (Set.Iic t) = μ.real (Set.Iic t)ᶜ := by
      rw [measureReal_compl measurableSet_Iic, probReal_univ]
    rw [hcomp]
    exact measureReal_mono (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx
      simp only [Set.mem_setOf_eq]
      rw [le_abs]; left; linarith) (measure_ne_top _ _)
