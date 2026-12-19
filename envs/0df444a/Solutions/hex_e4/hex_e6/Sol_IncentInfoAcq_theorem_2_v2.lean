-- Prove2me | solution 1 for IncentInfoAcq.theorem_2_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:29:11.549239+00:00
-- url     : https://prove2.me/submissions/96d95654-8de2-4f21-b42b-247d1093004c

import Theorems.hex_1c.hex_b6.Thm_IncentInfoAcq_optimize_cutoffs
import Theorems.hex_2c.hex_ca.Thm_IncentInfoAcq_cutoff_dominates
import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
open IncentInfoAcq Set Filter Topology MeasureTheory
private lemma cutoff_admissible (d : ℝ) : IsAdmissible (cutoff d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  · intro x
    unfold cutoff
    split_ifs <;> norm_num
  · apply HasCompactSupport.is_zero_at_infty
    refine HasCompactSupport.intro (K := Icc (-|d|) |d|) isCompact_Icc ?_
    intro x hx
    unfold cutoff
    rw [if_neg]
    intro h
    apply hx
    rw [mem_Icc, ← abs_le]
    exact h.trans (le_abs_self d)
private lemma precision_nonneg (F c : ℝ → ℝ) : 0 ≤ precisionOf F c := by
  unfold precisionOf
  split
  · rename_i h
    exact (Classical.choose_spec h).1.1.1
  · rfl

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEA : IncreasingElasticityAbove ϕ 1)
    (c : ℝ → ℝ) (hc : LowerSemicontinuousOn c (Set.Ici 0)) (hwp : WellPosed ϕ c)
    (hlim : (∃ L : ℝ, 1 < L ∧ ∀ᶠ lam in Filter.atTop, L ≤ c lam))
    (hpos : ∃ t, IsAdmissible t ∧ 0 < inducedPrecision ϕ c t) :
    ∃ dstar, IsDstar ϕ c dstar ∧ IsOptimal ϕ c (cutoff dstar) := by
  obtain ⟨t,ht,hp⟩ := hpos
  obtain ⟨d,hd,hle⟩ := cutoff_dominates ϕ hϕ hIEA c hwp t ht hp
  obtain ⟨D,hD,hmax⟩ := optimize_cutoffs ϕ hϕ hIEA c hc hwp hlim ⟨d,hd,hp.trans_le hle⟩
  have hD0 : 0 ≤ D := hD.choose_spec.1.1.1.trans hD.choose_spec.2.1.1
  have hpD : 0 ≤ inducedPrecision ϕ c (cutoff D) := precision_nonneg ..
  refine ⟨D,hD,cutoff_admissible D,?_,(cutoff_truthful ϕ hϕ D _ hD0 hpD).1⟩
  intro v hv
  by_cases hvp : 0 < inducedPrecision ϕ c v
  · obtain ⟨e,he,hle'⟩ := cutoff_dominates ϕ hϕ hIEA c hwp v hv hvp
    exact hle'.trans (hmax e he)
  · exact (not_lt.mp hvp).trans hpD
