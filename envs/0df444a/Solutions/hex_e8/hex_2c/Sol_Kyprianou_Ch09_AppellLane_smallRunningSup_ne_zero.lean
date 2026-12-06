-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.smallRunningSup_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:29:36.328265+00:00
-- url     : https://prove2.me/submissions/3b555821-e057-4f0c-bbf6-68e2f1ab2ee5

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- An exponential outer survival law suffices for every positive
neighbourhood of zero to have positive mass under the running-supremum law. -/
theorem solution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (f : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ) (hq : 0 < q)
    (hrc : ∀ᵐ w ∂P, ContinuousAt (fun s : ℝ≥0 => f s w) 0 ∧ f 0 w = 0)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (a : ℝ) (ha : 0 < a) :
    (P.prod ν) {p | sSup ((fun s : ℝ≥0 => f s p.1) ''
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e p.2}) < a} ≠ 0 := by
  intro hnull
  have hsections := Measure.measure_ae_null_of_prod_null hnull
  have hnot : ∀ᵐ w ∂P, False := by
    filter_upwards [hrc, hsections] with w hw hzero
    have hhalf : f 0 w < a / 2 := by rw [hw.2]; exact half_pos ha
    have hnbhd : (fun s : ℝ≥0 => f s w) ⁻¹' Set.Iio (a / 2) ∈ 𝓝 0 :=
      hw.1 (Iio_mem_nhds hhalf)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
    let t : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
    have ht : 0 < t := half_pos hr
    have hsmall : ∀ s : ℝ≥0, s ≤ t → f s w < a / 2 := by
      intro s hs
      apply hball
      change dist s 0 < r
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
      have hnn : 0 ≤ (s : ℝ) := s.2
      exact (abs_of_nonneg hnn).symm ▸ lt_of_le_of_lt hs (half_lt_self hr)
    have hsubset : {u | e u ≤ (t : WithTop ℝ≥0)} ⊆ Prod.mk w ⁻¹'
        {p | sSup ((fun s : ℝ≥0 => f s p.1) ''
          {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e p.2}) < a} := by
      intro u hu
      change sSup ((fun s : ℝ≥0 => f s w) ''
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e u}) < a
      refine lt_of_le_of_lt (csSup_le ?_ ?_) (half_lt_self ha)
      · refine ⟨f 0 w, 0, ?_, rfl⟩
        change (0 : WithTop ℝ≥0) ≤ e u
        exact bot_le
      · rintro _ ⟨s, hs, rfl⟩
        have hs' : s ≤ t := WithTop.coe_le_coe.mp (le_trans hs hu)
        exact (hsmall s hs').le
    have hm : ν {u | e u ≤ (t : WithTop ℝ≥0)} = 0 := measure_mono_null hsubset hzero
    have hUnion : {u | e u ≤ (t : WithTop ℝ≥0)} ∪
        {u | (t : WithTop ℝ≥0) < e u} = Set.univ := by
      ext u
      exact iff_true_intro (le_or_gt (e u) (t : WithTop ℝ≥0))
    have hle := measure_union_le (μ := ν)
      {u | e u ≤ (t : WithTop ℝ≥0)} {u | (t : WithTop ℝ≥0) < e u}
    rw [hUnion, measure_univ, hm, zero_add, hexp] at hle
    have hsmall' : ENNReal.ofReal (Real.exp (-q * (t : ℝ))) < 1 := by
      rw [← ENNReal.ofReal_one]
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
      simpa using (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) (NNReal.coe_pos.mpr ht))
    exact (not_lt_of_ge hle) hsmall'
  exact IsProbabilityMeasure.ne_zero P (by simpa using hnot)
