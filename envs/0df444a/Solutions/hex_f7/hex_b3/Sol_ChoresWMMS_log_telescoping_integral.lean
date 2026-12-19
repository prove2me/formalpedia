-- Prove2me | solution 1 for ChoresWMMS.log_telescoping_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:58:13.053129+00:00
-- url     : https://prove2.me/submissions/7a53b76c-03e1-4fda-b264-68630091302e

import Mathlib

open MeasureTheory Filter Topology Set intervalIntegral

namespace FRU

theorem ii_h (f : ℝ → ℝ) (hf : AntitoneOn f (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f t * t⁻¹) volume a b := by
  have hsub : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hab]; intro x hx; exact lt_of_lt_of_le ha hx.1
  apply IntervalIntegrable.mul_continuousOn
  · exact (hf.mono hsub).intervalIntegrable
  · apply ContinuousOn.inv₀ continuousOn_id
    intro x hx; exact ne_of_gt (hsub hx)

theorem ii_hs (f : ℝ → ℝ) (hf : AntitoneOn f (Ioi 0)) {s : ℝ} (hs : 1 ≤ s) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : IntervalIntegrable (fun t => f (s * t) * t⁻¹) volume a b := by
  have hsub : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hab]; intro x hx; exact lt_of_lt_of_le ha hx.1
  apply IntervalIntegrable.mul_continuousOn
  · apply AntitoneOn.intervalIntegrable
    intro x hx y hy hxy
    apply hf (by simp only [mem_Ioi]; have := hsub hx; simp only [mem_Ioi] at this; positivity)
      (by simp only [mem_Ioi]; have := hsub hy; simp only [mem_Ioi] at this; positivity)
    exact mul_le_mul_of_nonneg_left hxy (by linarith)
  · apply ContinuousOn.inv₀ continuousOn_id
    intro x hx; exact ne_of_gt (hsub hx)

end FRU

open FRU

theorem solution (f : ℝ → ℝ) (L T₀ s : ℝ) (hf : AntitoneOn f (Ioi 0))
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hT₀ : 0 < T₀) (hzero : ∀ t, T₀ ≤ t → f t = 0)
    (hs : 1 ≤ s) :
    IntegrableOn (fun t => (f t - f (s * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi 0, (f t - f (s * t)) / t = L * Real.log s := by
  set g : ℝ → ℝ := fun t => (f t - f (s * t)) / t with hg
  have hs0 : 0 < s := by linarith
  have hgeq : ∀ t, g t = f t * t⁻¹ - f (s * t) * t⁻¹ := by
    intro t; simp only [hg]; ring
  -- g vanishes beyond T₀
  have hgz : ∀ t, T₀ ≤ t → g t = 0 := by
    intro t ht
    have h1 := hzero t ht
    have h2 := hzero (s * t) (by nlinarith)
    simp [hg, h1, h2]
  -- g is nonnegative on (0,∞)
  have hgnn : ∀ t, 0 < t → 0 ≤ g t := by
    intro t ht
    have : f (s * t) ≤ f t := hf (mem_Ioi.2 ht) (mem_Ioi.2 (by positivity)) (by nlinarith)
    exact div_nonneg (by linarith) (le_of_lt ht)
  -- f ≤ L on (0,∞)
  have hfL : ∀ t, 0 < t → f t ≤ L := by
    intro t ht
    apply ge_of_tendsto hL
    filter_upwards [Ioo_mem_nhdsGT ht] with x hx
    exact hf (mem_Ioi.2 hx.1) (mem_Ioi.2 ht) (le_of_lt hx.2)
  -- key identity
  have hkey : ∀ ε, 0 < ε → ε ≤ T₀ →
      ∫ t in ε..T₀, g t = ∫ t in ε..(s * ε), f t * t⁻¹ := by
    intro ε hε hεT
    have hsε : ε ≤ s * ε := by nlinarith
    have hsT : T₀ ≤ s * T₀ := by nlinarith
    have e1 : ∫ t in ε..T₀, g t =
        (∫ t in ε..T₀, f t * t⁻¹) - ∫ t in ε..T₀, f (s * t) * t⁻¹ := by
      rw [← intervalIntegral.integral_sub (ii_h f hf hε hεT) (ii_hs f hf hs hε hεT)]
      apply intervalIntegral.integral_congr; intro t _; exact hgeq t
    have e2 : ∫ t in ε..T₀, f (s * t) * t⁻¹ = ∫ t in (s * ε)..(s * T₀), f t * t⁻¹ := by
      have : ∀ t, f (s * t) * t⁻¹ = s * (f (s * t) * (s * t)⁻¹) := by
        intro t
        by_cases ht : t = 0
        · simp [ht]
        · field_simp
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun u => f u * u⁻¹) (ne_of_gt hs0), smul_eq_mul]
      field_simp
    have e3 : ∫ t in T₀..(s * T₀), f t * t⁻¹ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le hsT] at ht
        simp [hzero t ht.1]
    have hεsT : s * ε ≤ T₀ ∨ T₀ ≤ s * ε := le_total _ _
    rw [e1, e2]
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      (ii_h f hf hε hsε) (ii_h f hf (by positivity) (by nlinarith : s * ε ≤ s * T₀))
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      (ii_h f hf hε hεT) (ii_h f hf hT₀ hsT)
    have a3 : ∫ t in ε..(s * T₀), f t * t⁻¹ = (∫ t in ε..T₀, f t * t⁻¹) + 0 := by
      rw [← e3]; exact a2.symm
    linarith
  -- bounds on the short integral
  have hbound : ∀ ε, 0 < ε → f (s * ε) * Real.log s ≤ ∫ t in ε..(s * ε), f t * t⁻¹ ∧
      ∫ t in ε..(s * ε), f t * t⁻¹ ≤ f ε * Real.log s := by
    intro ε hε
    have hsε : ε ≤ s * ε := by nlinarith
    have hlog : ∫ t in ε..(s * ε), t⁻¹ = Real.log s := by
      rw [integral_inv_of_pos hε (by positivity)]; congr 1; field_simp
    have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε (s * ε) := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx; rw [uIcc_of_le hsε] at hx; exact ne_of_gt (lt_of_lt_of_le hε hx.1)
    constructor
    · rw [← hlog, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hsε (hinv.const_mul _) (ii_h f hf hε hsε)
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      have : f (s * ε) ≤ f t := hf (mem_Ioi.2 ht0) (mem_Ioi.2 (by positivity)) ht.2
      exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 (le_of_lt ht0))
    · rw [← hlog, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hsε (ii_h f hf hε hsε) (hinv.const_mul _)
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      have : f t ≤ f ε := hf (mem_Ioi.2 hε) (mem_Ioi.2 ht0) ht.1
      exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 (le_of_lt ht0))
  -- limit of the short integral
  have hsε_t : Tendsto (fun ε => s * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun ε : ℝ => s * ε) (𝓝 0) (𝓝 (s * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mem_Ioi.2 (mul_pos hs0 hx)
  have hlim : Tendsto (fun ε => ∫ t in ε..(s * ε), f t * t⁻¹) (𝓝[>] 0) (𝓝 (L * Real.log s)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((hL.comp hsε_t).mul_const _) (hL.mul_const _)
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact (hbound x hx).1
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact (hbound x hx).2
  -- integrability on (0, T₀]
  have hgi : ∀ ε, 0 < ε → ε ≤ T₀ → IntervalIntegrable g volume ε T₀ := by
    intro ε hε hεT
    have := (ii_h f hf hε hεT).sub (ii_hs f hf hs hε hεT)
    exact this.congr (by intro t _; exact (hgeq t).symm)
  have hIoc : IntegrableOn g (Ioc 0 T₀) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := L * Real.log s)
      (a := fun ε : ℝ => if 0 < ε then min ε T₀ else T₀) (b := fun _ => T₀) (l := 𝓝[>] 0)
      ?_ ?_ tendsto_const_nhds ?_
    · intro ε
      by_cases hε : 0 < ε
      · simp only [if_pos hε]
        have := hgi (min ε T₀) (lt_min hε hT₀) (min_le_right _ _)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (min_le_right _ _)).1 this
      · simp only [if_neg hε, Ioc_self]; exact integrableOn_empty
    · have : Tendsto (fun ε : ℝ => min ε T₀) (𝓝 0) (𝓝 (min 0 T₀)) :=
        tendsto_id.min tendsto_const_nhds
      rw [min_eq_left (le_of_lt hT₀)] at this
      apply (this.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [if_pos (mem_Ioi.1 hx)]
    · filter_upwards [Ioo_mem_nhdsGT hT₀] with ε hε
      simp only [if_pos hε.1]
      rw [min_eq_left (le_of_lt hε.2)]
      rw [← intervalIntegral.integral_of_le (le_of_lt hε.2)]
      have hnorm : ∫ x in ε..T₀, ‖g x‖ = ∫ x in ε..T₀, g x := by
        apply intervalIntegral.integral_congr; intro t ht
        rw [uIcc_of_le (le_of_lt hε.2)] at ht
        exact Real.norm_of_nonneg (hgnn t (lt_of_lt_of_le hε.1 ht.1))
      rw [hnorm, hkey ε hε.1 (le_of_lt hε.2)]
      exact le_trans (hbound ε hε.1).2 (mul_le_mul_of_nonneg_right (hfL ε hε.1)
        (Real.log_nonneg hs))
  have hIoi : IntegrableOn g (Ioi T₀) := by
    apply (integrableOn_zero (s := Ioi T₀) (μ := volume)).congr_fun
    · intro t ht; exact (hgz t (le_of_lt ht)).symm
    · exact measurableSet_Ioi
  have hsplit : Ioi (0:ℝ) = Ioc 0 T₀ ∪ Ioi T₀ := (Ioc_union_Ioi_eq_Ioi (le_of_lt hT₀)).symm
  have hint : IntegrableOn g (Ioi 0) := by rw [hsplit]; exact hIoc.union hIoi
  refine ⟨hint, ?_⟩
  have hval : ∫ t in Ioi 0, g t = ∫ t in (0:ℝ)..T₀, g t := by
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc hIoi,
      intervalIntegral.integral_of_le (le_of_lt hT₀)]
    have : ∫ t in Ioi T₀, g t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ))
        (fun t ht => hgz t (le_of_lt ht))]
      simp
    rw [this, add_zero]
  rw [hval]
  -- continuity of the primitive at 0
  have hcont := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
    (a := 0) (b := T₀) (f := g) (by rw [uIcc_of_le (le_of_lt hT₀)]; exact (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume) (f := g) (a := 0) (b := T₀)).2 hIoc)
  have h0mem : (0:ℝ) ∈ uIcc 0 T₀ := left_mem_uIcc
  have htend : Tendsto (fun ε => ∫ t in ε..T₀, g t) (𝓝[>] 0) (𝓝 (∫ t in (0:ℝ)..T₀, g t)) := by
    have h1 := ((hcont 0 h0mem).mono_of_mem_nhdsWithin (s := Ioi 0) (by
      rw [uIcc_of_le (le_of_lt hT₀)]
      exact mem_of_superset (Ioo_mem_nhdsGT hT₀) Ioo_subset_Icc_self)).tendsto
    simpa using h1
  apply tendsto_nhds_unique htend
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT hT₀] with ε hε
  exact (hkey ε hε.1 (le_of_lt hε.2)).symm
