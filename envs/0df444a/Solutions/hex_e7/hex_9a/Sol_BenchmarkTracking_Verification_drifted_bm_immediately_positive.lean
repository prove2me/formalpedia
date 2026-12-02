-- Prove2me | solution 1 for BenchmarkTracking.Verification.drifted_bm_immediately_positive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:36:20.705662+00:00
-- url     : https://prove2.me/submissions/6f9d4e95-b24f-42d7-a379-89dc50d0e52f

import Mathlib
import Theorems.hex_a2.hex_11.Thm_ProbabilityTheory_IsBrownianReal_reflection

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification.IP

theorem gauss_half : (gaussianReal 0 1) (Ioi 0) + (gaussianReal 0 1) (Ioi 0) = 1 := by
  set N := gaussianReal 0 1 with hN
  haveI : NullSingletonClass N := nullSingletonClass_gaussianReal one_ne_zero
  have hsym : N (Iic 0) = N (Ioi 0) := by
    have hm : N.map (fun x => -x) = N := by rw [hN, gaussianReal_map_neg, neg_zero]
    have h1 : N (Iic 0) = N (Iio 0) := by
      rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton 0),
        measure_singleton, add_zero]
    calc N (Iic 0) = N (Iio 0) := h1
      _ = (N.map (fun x => -x)) (Iio 0) := by rw [hm]
      _ = N ((fun x => -x) ⁻¹' Iio 0) := Measure.map_apply measurable_neg measurableSet_Iio
      _ = N (Ioi 0) := by congr 1; ext x; simp
  have := measure_add_measure_compl (μ := N) (measurableSet_Iic (a := (0:ℝ)))
  rw [compl_Iic, hsym, measure_univ] at this
  exact this

theorem rat_approx {g : ℝ → ℝ} (hg : Continuous g) {s t c : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) (h : c < g s) : ∃ q : ℚ, 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ t ∧ c < g q := by
  have hev : ∀ᶠ u in 𝓝 s, c < g u := hg.continuousAt.eventually (lt_mem_nhds h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hlt : max (s - δ) 0 < min (s + δ) t := by
    apply max_lt <;> apply lt_min <;> linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  refine ⟨q, (le_max_right _ _).trans hq1.le, hq2.le.trans (min_le_right _ _), ?_⟩
  apply hball
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [le_max_left (s - δ) 0, min_le_left (s + δ) t]

/-- the event that `a s + σ X_s > 0` for some rational `s ∈ [0, ε]` -/
def Aev {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a σ ε : ℝ) : Set Ω :=
  {ω | ∃ q : ℚ, 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ ε ∧ 0 < a * q + σ * X (q:ℝ).toNNReal ω}

theorem Aev_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (X t)) (a σ ε : ℝ) : MeasurableSet (Aev X a σ ε) := by
  have : Aev X a σ ε = ⋃ q : ℚ, ⋃ (_ : 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ ε),
      {ω | 0 < a * q + σ * X (q:ℝ).toNNReal ω} := by
    ext ω; simp [Aev, and_assoc]
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (((hm _).const_mul σ).const_add _)

theorem Aev_mono {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {a σ ε ε' : ℝ} (h : ε ≤ ε') :
    Aev X a σ ε ⊆ Aev X a σ ε' := by
  rintro ω ⟨q, h0, h1, h2⟩; exact ⟨q, h0, h1.trans h, h2⟩

/-- Brownian motion with drift becomes positive immediately: almost surely, for every `ε > 0` there
is `s ∈ [0, ε]` with `a s + σ X_s > 0`. -/
theorem drifted_immediately_positive' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun t => X t ω)) (a σ : ℝ)
    (hσ : 0 < σ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ s : ℝ≥0, (s : ℝ) ≤ ε ∧ 0 < a * s + σ * X s ω := by
  set N := gaussianReal 0 1 with hN
  set x : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hx
  have hxpos : ∀ n, 0 < x n := fun n => by simp only [hx]; positivity
  set δ : ℕ → ℝ := fun n => σ * x n / (|a| + 1) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by
    simp only [hδ]; have := hxpos n; positivity
  set t : ℕ → ℝ := fun n => δ n ^ 2 with htd
  have htpos : ∀ n, 0 < t n := fun n => by simp only [htd]; have := hδpos n; positivity
  set c : ℕ → ℝ := fun n => δ n * x n with hcd
  -- the key estimate: P (Aev t_n)ᶜ ≤ 1 - 2 N(Ici x_n)
  have hlaw : ∀ n, P {ω | c n ≤ X (t n).toNNReal ω} = N (Ici (x n)) := by
    intro n
    have hL := hX.toIsPreBrownianReal.hasLaw_eval (t n).toNNReal
    have hmap : N.map (fun y => Real.sqrt (t n) * y) = gaussianReal 0 (t n).toNNReal := by
      rw [hN, gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp only [NNReal.coe_mk, NNReal.coe_one, mul_one,
        Real.coe_toNNReal _ (htpos n).le]
      exact Real.sq_sqrt (htpos n).le
    have hsq : Real.sqrt (t n) = δ n := by
      simp only [htd]; exact Real.sqrt_sq (hδpos n).le
    calc P {ω | c n ≤ X (t n).toNNReal ω} = P (X (t n).toNNReal ⁻¹' Ici (c n)) := rfl
      _ = (P.map (X (t n).toNNReal)) (Ici (c n)) :=
          (Measure.map_apply (hm _) measurableSet_Ici).symm
      _ = (N.map (fun y => Real.sqrt (t n) * y)) (Ici (c n)) := by rw [hL.map_eq, hmap]
      _ = N ((fun y => Real.sqrt (t n) * y) ⁻¹' Ici (c n)) :=
          Measure.map_apply (measurable_const.mul measurable_id) measurableSet_Ici
      _ = N (Ici (x n)) := by
          congr 1; ext y
          simp only [mem_preimage, mem_Ici, hsq, hcd]
          constructor
          · intro h; exact le_of_mul_le_mul_left h (hδpos n)
          · intro h; exact mul_le_mul_of_nonneg_left h (hδpos n).le
  have hsub : ∀ n, {ω | ((c n : ℝ) : EReal) ≤ ⨆ s ≤ (t n).toNNReal, (X s ω).toEReal} ⊆
      Aev X a σ (t n) := by
    intro n ω hω
    have hc' : |a| * t n / σ < c n := by
      simp only [hcd, htd, hδ]
      have h1 := hxpos n
      rw [div_lt_iff₀ hσ]
      have h2 : 0 < |a| + 1 := by positivity
      field_simp
      nlinarith [abs_nonneg a, mul_pos h1 h1, mul_pos (mul_pos h1 h1) hσ]
    have hlt : ((|a| * t n / σ : ℝ) : EReal) < ⨆ s ≤ (t n).toNNReal, (X s ω).toEReal :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc') hω
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hst, hs2⟩ := lt_iSup_iff.mp hs
    have hs3 : |a| * t n / σ < X s ω := EReal.coe_lt_coe_iff.mp hs2
    have hg : Continuous (fun u : ℝ => X u.toNNReal ω) := (hc ω).comp continuous_real_toNNReal
    have hst' : (s : ℝ) ≤ t n := (Real.le_toNNReal_iff_coe_le (htpos n).le).mp hst
    obtain ⟨q, hq0, hqt, hq⟩ := rat_approx (c := |a| * t n / σ) hg s.2 hst' (htpos n)
      (by convert hs3 using 2; simp)
    refine ⟨q, hq0, hqt, ?_⟩
    have : -(|a| * t n) ≤ a * q := by
      have e1 : -|a| * q ≤ a * q := mul_le_mul_of_nonneg_right (neg_abs_le a) hq0
      have e2 : |a| * q ≤ |a| * t n := mul_le_mul_of_nonneg_left hqt (abs_nonneg a)
      linarith
    have h4 := (div_lt_iff₀ hσ).mp hq
    nlinarith
  have hbound : ∀ n, P (Aev X a σ (t n))ᶜ ≤ 1 - 2 * N (Ici (x n)) := by
    intro n
    rw [prob_compl_eq_one_sub (Aev_meas hm a σ (t n))]
    gcongr
    have hrefl := ProbabilityTheory.IsBrownianReal.reflection hX
      (Real.toNNReal_pos.mpr (htpos n)) (c := c n) (by have := hδpos n; have := hxpos n; positivity)
    rw [measureReal_def, measureReal_def] at hrefl
    have heq : P {ω | ((c n : ℝ) : EReal) ≤ ⨆ s ≤ (t n).toNNReal, (X s ω).toEReal} =
        2 * P {ω | c n ≤ X (t n).toNNReal ω} := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hrefl, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_ofNat]
    rw [← hlaw n, ← heq]
    exact measure_mono (hsub n)
  -- limit
  have hmono : Monotone (fun n => Ici (x n)) := by
    intro m n hmn
    apply Ici_subset_Ici.mpr
    simp only [hx]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hU : (⋃ n, Ici (x n)) = Ioi 0 := by
    ext y; simp only [mem_iUnion, mem_Ici, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; exact (hxpos n).trans_le hn
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
      exact ⟨n, by simp only [hx]; exact hn.le⟩
  have hlim : Tendsto (fun n => N (Ici (x n))) atTop (𝓝 (N (Ioi 0))) := by
    have := tendsto_measure_iUnion_atTop (μ := N) hmono
    rw [hU] at this
    exact this
  have hlim2 : Tendsto (fun n => 1 - 2 * N (Ici (x n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * N (Ici (x n))) atTop (𝓝 (2 * N (Ioi 0))) :=
      ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num))
    have h2 := ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    rw [two_mul, gauss_half, tsub_self] at h2
    exact h2
  -- each complement is null
  have hnull : ∀ m : ℕ, P (Aev X a σ (t m))ᶜ = 0 := by
    intro m
    apply le_antisymm _ zero_le
    apply ge_of_tendsto hlim2
    filter_upwards [eventually_ge_atTop m] with n hn
    refine le_trans (measure_mono ?_) (hbound n)
    apply compl_subset_compl.mpr
    apply Aev_mono
    simp only [htd, hδ, hx]
    have h1 : 1 / ((n:ℝ) + 1) ≤ 1 / ((m:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
    have h3 : 0 < |a| + 1 := by positivity
    gcongr
  have hall : P (⋃ m : ℕ, (Aev X a σ (t m))ᶜ) = 0 := measure_iUnion_null hnull
  rw [ae_iff]
  apply measure_mono_null _ hall
  intro ω hω
  simp only [mem_setOf_eq, not_forall] at hω
  obtain ⟨ε, hε, hno⟩ := hω
  -- find m with t m ≤ ε
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hx0 : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have : Tendsto (fun n => (σ * x n / (|a| + 1)) ^ 2) atTop (𝓝 ((σ * 0 / (|a| + 1)) ^ 2)) :=
      (((hx0.const_mul σ).div_const _).pow 2)
    simpa [htd, hδ] using this
  obtain ⟨m, hm'⟩ := (ht0.eventually (gt_mem_nhds hε)).exists
  refine mem_iUnion.mpr ⟨m, fun hA => ?_⟩
  obtain ⟨q, hq0, hqt, hq⟩ := hA
  apply hno
  refine ⟨(q:ℝ).toNNReal, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ hq0]; linarith
  · rw [Real.coe_toNNReal _ hq0]; exact hq

end BenchmarkTracking.Verification.IP

open BenchmarkTracking.Verification.IP

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun t => X t ω)) (a σ : ℝ)
    (hσ : 0 < σ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ s : ℝ≥0, (s : ℝ) ≤ ε ∧ 0 < a * s + σ * X s ω :=
  drifted_immediately_positive' hX hm hc a σ hσ
