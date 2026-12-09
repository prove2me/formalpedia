-- Prove2me | solution 1 for Prove2MeMeylenderThalmaierTruncatedSquare.better_near_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T04:45:37.931326+00:00
-- url     : https://prove2.me/submissions/dc569776-d903-400e-9ad0-abc4ff78720c

import Mathlib
import Definitions.hex_4e.hex_26.Def_Prove2MeMeylenderThalmaierTruncatedSquare

open MeasureTheory Prove2MeMeylenderThalmaierTruncatedSquare

namespace MTTSHelp

lemma vol_cc (f g : ℝ → ℝ) (l u : ℝ) (hlu : l ≤ u) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x ∈ Set.Icc l u, f x ≤ g x) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} =
      ENNReal.ofReal (∫ x in l..u, (g x - f x)) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} :=
    measurableSet_region_between_cc hf.measurable hg.measurable measurableSet_Icc
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  have key : ∀ x, volume (Prod.mk x ⁻¹'
      {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)})
      = Set.indicator (Set.Icc l u) (fun x => ENNReal.ofReal (g x - f x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc l u
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)}
          = Set.Icc (f x) (g x) := by
        ext y; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [this, Real.volume_Icc, Set.indicator_of_mem hx]
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)}
          = ∅ := by
        ext y; exact ⟨fun h => absurd h.1 hx, fun h => h.elim⟩
      rw [this, measure_empty, Set.indicator_of_notMem hx]
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hlu,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal]
  · exact (hg.sub hf).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Pi.zero_apply]
    linarith [hfg x hx]

lemma int_lin (k m l u : ℝ) : ∫ x in l..u, (k * x + m) = k * (u ^ 2 - l ^ 2) / 2 + m * (u - l) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  · simp [integral_id]; ring
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact intervalIntegrable_const

lemma area_par (a : ℝ) (ha : 0 < a) (ha' : a < 1) : area (parallelogram a) = 1 / (2 - a) := by
  have h2a : 0 < 2 - a := by linarith
  set r := 1 / (2 - a) with hr
  have hr0 : 0 ≤ r := by positivity
  have hset : parallelogram a = {p : ℝ × ℝ | p.1 ∈ Set.Icc (-r) r ∧ p.2 ∈ Set.Icc
      ((fun x => max (x - 1/2) ((a-1)*x - 1/2)) p.1) ((fun x => min (x + 1/2) ((a-1)*x + 1/2)) p.1)} := by
    ext ⟨x, y⟩
    simp only [parallelogram, Set.mem_ofPred_eq, Set.mem_Icc, abs_le, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hx1 : (2 - a) * x ≤ 1 := by linarith
      have hx2 : -1 ≤ (2 - a) * x := by linarith
      refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rw [hr, neg_le, ← le_div_iff₀' h2a] at *
        rw [le_div_iff₀ h2a]; linarith
      · rw [hr, le_div_iff₀ h2a]; linarith
    · rintro ⟨_, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hint : ∫ x in (-r)..r, (min (x + 1/2) ((a-1)*x + 1/2) - max (x - 1/2) ((a-1)*x - 1/2))
      = 1 / (2 - a) := by
    have hc : Continuous (fun x : ℝ => min (x + 1/2) ((a-1)*x + 1/2) - max (x - 1/2) ((a-1)*x - 1/2)) := by
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have e1 : ∫ x in (-r)..0, (min (x + 1/2) ((a-1)*x + 1/2) - max (x - 1/2) ((a-1)*x - 1/2))
        = ∫ x in (-r)..0, ((2 - a) * x + 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have : x ≤ (a-1)*x := by nlinarith [hx.2]
      simp only
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have e2 : ∫ x in (0:ℝ)..r, (min (x + 1/2) ((a-1)*x + 1/2) - max (x - 1/2) ((a-1)*x - 1/2))
        = ∫ x in (0:ℝ)..r, ((a - 2) * x + 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hr0] at hx
      have : (a-1)*x ≤ x := by nlinarith [hx.1]
      simp only
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [e1, e2, int_lin, int_lin, hr]
    field_simp
    ring
  unfold area
  rw [hset, vol_cc (fun x => max (x - 1/2) ((a-1)*x - 1/2)) (fun x => min (x + 1/2) ((a-1)*x + 1/2))
    (-r) r (by linarith) (by fun_prop) (by fun_prop), hint,
    ENNReal.toReal_ofReal (by positivity)]
  intro x hx
  simp only [Set.mem_Icc] at hx
  simp only [le_min_iff, max_le_iff]
  have : (2 - a) * x ≤ 1 := by rw [hr, le_div_iff₀ h2a] at hx; linarith [hx.2]
  have : -1 ≤ (2 - a) * x := by
    have := hx.1; rw [hr, neg_le, le_div_iff₀ h2a] at this; linarith
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma area_cut (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    area (cutSquare a b) = 1 - a * b / 2 := by
  have hset : cutSquare a b = {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc
      ((fun _ => (0:ℝ)) p.1) ((fun x => min 1 ((cutoff a b - b * x) / a)) p.1)} := by
    ext ⟨x, y⟩
    simp only [cutSquare, cutoff, Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨hx, ⟨h1, h2⟩, h3⟩
      exact ⟨hx, h1, h2, by rw [le_div_iff₀ ha]; linarith⟩
    · rintro ⟨hx, h1, h2, h3⟩
      rw [le_div_iff₀ ha] at h3
      exact ⟨hx, ⟨h1, h2⟩, by linarith⟩
  have hint : ∫ x in (0:ℝ)..1, (min 1 ((cutoff a b - b * x) / a) - 0) = 1 - a * b / 2 := by
    have hc : Continuous (fun x : ℝ => min 1 ((cutoff a b - b * x) / a) - 0) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - a) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have e1 : ∫ x in (0:ℝ)..(1 - a), (min 1 ((cutoff a b - b * x) / a) - 0)
        = ∫ x in (0:ℝ)..(1 - a), (0 * x + 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [min_eq_left]
      · ring
      · rw [le_div_iff₀ ha, cutoff]; nlinarith [hx.2]
    have e2 : ∫ x in (1 - a)..1, (min 1 ((cutoff a b - b * x) / a) - 0)
        = ∫ x in (1 - a)..1, ((-b / a) * x + cutoff a b / a) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [min_eq_right]
      · field_simp; ring
      · rw [div_le_iff₀ ha, cutoff]; nlinarith [hx.1]
    rw [e1, e2, int_lin, int_lin, cutoff]
    field_simp
    ring
  unfold area
  rw [hset, vol_cc (fun _ => (0:ℝ)) (fun x => min 1 ((cutoff a b - b * x) / a)) 0 1
    zero_le_one (by fun_prop) (by fun_prop), hint,
    ENNReal.toReal_ofReal (by nlinarith)]
  intro x hx
  simp only [Set.mem_Icc] at hx
  simp only [le_min_iff]
  refine ⟨zero_le_one, ?_⟩
  apply div_nonneg _ ha.le
  rw [cutoff]; nlinarith [hx.2]


lemma par_convex (a : ℝ) (t : ℝ × ℝ) : Convex ℝ {p : ℝ × ℝ | t + p ∈ parallelogram a} := by
  intro x hx y hy μ ν hμ hν hμν
  have hν' : ν = 1 - μ := by linarith
  subst hν'
  simp only [Set.mem_ofPred_eq, parallelogram, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, abs_le] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 hμ, mul_le_mul_of_nonneg_left h5 hν]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hμ, mul_le_mul_of_nonneg_left h6 hν]
  · nlinarith [mul_le_mul_of_nonneg_left h3 hμ, mul_le_mul_of_nonneg_left h7 hν]
  · nlinarith [mul_le_mul_of_nonneg_left h4 hμ, mul_le_mul_of_nonneg_left h8 hν]

lemma par_neg (a : ℝ) (p : ℝ × ℝ) (hp : p ∈ parallelogram a) : -p ∈ parallelogram a := by
  simp only [parallelogram, Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, abs_le] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma fits_h (a : ℝ) (ha : 0 < a) (ha' : a < 1) : Fits (parallelogram a) horizontal 1 := by
  refine ⟨(-1/2, 0), ?_⟩
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy⟩
  simp only at hx0 hx1 hy
  subst hy
  simp only [parallelogram, Set.mem_ofPred_eq, one_smul, Prod.mk_add_mk, abs_le]
  refine ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

lemma fits_v (a : ℝ) : Fits (parallelogram a) vertical 1 := by
  refine ⟨(0, -1/2), ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy0, hy1⟩
  simp only at hx hy0 hy1
  subst hx
  simp only [parallelogram, Set.mem_ofPred_eq, one_smul, Prod.mk_add_mk, abs_le]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma fits_tri_aux (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    ∃ t : Plane, ∀ p ∈ normalTriangle a b, t + p ∈ parallelogram a := by
  set c := cutoff a b with hcdef
  have hc : 0 < c := by rw [hcdef, cutoff]; nlinarith
  set q := (1 - a) * b / c with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; apply div_nonneg _ hc.le; nlinarith
  have hsum : a / c + q = 1 := by
    rw [hqdef, ← add_div, div_eq_one_iff_eq hc.ne', hcdef, cutoff]; ring
  have hac0 : 0 ≤ a / c := div_nonneg ha.le hc.le
  have hbc0 : 0 ≤ b / c := div_nonneg hb.le hc.le
  have hbc1 : b / c ≤ 1 := by
    rw [div_le_one hc, hcdef, cutoff]; nlinarith
  have hqb : (a - 1) * (b / c) = -q := by rw [hqdef]; ring
  set t1 := -q / (2 - a) with ht1
  set t2 := t1 + 1/2 with ht2
  have e1 : t1 - t2 = -1/2 := by rw [ht2]; ring
  have h2a : (2 - a) ≠ 0 := by linarith
  have e2 : -t2 + (a - 1) * t1 = q - 1/2 := by
    rw [ht2, ht1]; field_simp; ring
  have hna : -a / c = -(a / c) := neg_div c a
  refine ⟨(t1, t2), ?_⟩
  intro p hp
  have hsub : ({(0,0),(b/c,0),(0,-a/c)} : Set Plane) ⊆ {p : Plane | (t1, t2) + p ∈ parallelogram a} := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;>
      simp only [Set.mem_ofPred_eq, parallelogram, Prod.mk_add_mk, abs_le]
    · refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  exact convexHull_min hsub (par_convex a _) hp

lemma fits_tri (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    Fits (parallelogram a) (normalTriangle a b) 1 := by
  obtain ⟨t, ht⟩ := fits_tri_aux a b ha ha' hb hb'
  exact ⟨t, fun p hp => by rw [one_smul]; exact ht p hp⟩

lemma fits_ntri (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    Fits (parallelogram a) ((fun p => -p) '' normalTriangle a b) 1 := by
  obtain ⟨t, ht⟩ := fits_tri_aux a b ha ha' hb hb'
  refine ⟨-t, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := par_neg a _ (ht q hq)
  rw [neg_add] at this
  simp only [one_smul]
  exact this

lemma upper (a s : ℝ) (h : Fits (parallelogram a) horizontal s) : s ≤ 1 := by
  obtain ⟨t, ht⟩ := h
  have h0 := ht (0, 0) ⟨⟨le_refl _, zero_le_one⟩, rfl⟩
  have h1 := ht (1, 0) ⟨⟨zero_le_one, le_refl _⟩, rfl⟩
  simp only [parallelogram, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, abs_le] at h0 h1
  linarith [h0.1.1, h1.1.2]

lemma cover_one (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    coverScale a b (parallelogram a) = 1 := by
  unfold coverScale
  apply IsGreatest.csSup_eq
  refine ⟨⟨zero_le_one, fits_h a ha ha', fits_v a, fits_tri a b ha ha' hb hb',
    fits_ntri a b ha ha' hb hb'⟩, ?_⟩
  rintro s ⟨_, hh, _, _, _⟩
  exact upper a s hh

lemma inv_eq (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    inverseRatio a b (parallelogram a) = (2 - a * b) / (2 - a) := by
  unfold inverseRatio
  rw [cover_one a b ha ha' hb hb', area_par a ha ha', area_cut a b ha ha' hb hb']
  have : (2 - a) ≠ 0 := by linarith
  field_simp

lemma trap_one (a : ℝ) (ha : 0 < a) (ha' : a < 1) : trapezoidInverse a 1 = 1 + a * (1 - a) / 2 := by
  have hd : (1:ℝ) - (1 - 1/(a+1-a*1))^2 - (1 - a/(a+1-a*1))^2
      - (1 - (1 - 1/(a+1-a*1)) - (1 - a/(a+1-a*1)))^2 = 2*a*(1-a) := by
    rw [show a + 1 - a*1 = 1 by ring]; ring
  show 1 + ((1 - 1/(a+1-a*1))^2 + (1 - a/(a+1-a*1))^2) * (1 - (1 - 1/(a+1-a*1))
      - (1 - a/(a+1-a*1)))^2 / ((1:ℝ) - (1 - 1/(a+1-a*1))^2 - (1 - a/(a+1-a*1))^2
      - (1 - (1 - 1/(a+1-a*1)) - (1 - a/(a+1-a*1)))^2) = _
  rw [hd, show a + 1 - a*1 = 1 by ring]
  have : a * (1 - a) ≠ 0 := mul_ne_zero ha.ne' (by linarith)
  have : (1 - a) ≠ 0 := by linarith
  field_simp
  ring

lemma trap_cont (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ContinuousAt (fun b => trapezoidInverse a b) 1 := by
  have hc : ContinuousAt (fun b => cutoff a b) 1 := by unfold cutoff; fun_prop
  have hc1 : cutoff a 1 = 1 := by unfold cutoff; ring
  have hα : ContinuousAt (fun b => 1 - b / cutoff a b) 1 :=
    continuousAt_const.sub (continuousAt_id.div hc (by rw [hc1]; norm_num))
  have hβ : ContinuousAt (fun b => 1 - a / cutoff a b) 1 :=
    continuousAt_const.sub (continuousAt_const.div hc (by rw [hc1]; norm_num))
  have hden : (1:ℝ) - (1 - 1 / cutoff a 1)^2 - (1 - a / cutoff a 1)^2
      - (1 - (1 - 1 / cutoff a 1) - (1 - a / cutoff a 1))^2 ≠ 0 := by
    rw [hc1]
    have : 0 < a * (1 - a) := mul_pos ha (by linarith)
    intro h0
    nlinarith
  show ContinuousAt (fun b => 1 + ((1 - b / cutoff a b)^2 + (1 - a / cutoff a b)^2)
      * (1 - (1 - b / cutoff a b) - (1 - a / cutoff a b))^2
      / (1 - (1 - b / cutoff a b)^2 - (1 - a / cutoff a b)^2
      - (1 - (1 - b / cutoff a b) - (1 - a / cutoff a b))^2)) 1
  exact continuousAt_const.add ((((hα.pow 2).add (hβ.pow 2)).mul
    (((continuousAt_const.sub hα).sub hβ).pow 2)).div
    (((continuousAt_const.sub (hα.pow 2)).sub (hβ.pow 2)).sub
      (((continuousAt_const.sub hα).sub hβ).pow 2)) hden)

end MTTSHelp

open Prove2MeMeylenderThalmaierTruncatedSquare in
theorem solution (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ b₀ : ℝ, b₀ < 1 ∧ ∀ b : ℝ, 0 < b → b₀ < b → b < 1 →
      coverScale a b (parallelogram a)=1 ∧
      inverseRatio a b (parallelogram a)=(2-a*b)/(2-a) ∧
      inverseRatio a b (parallelogram a) < trapezoidInverse a b := by
  have hFc : ContinuousAt (fun b => trapezoidInverse a b - (2 - a * b) / (2 - a)) 1 :=
    (MTTSHelp.trap_cont a ha ha').sub (by fun_prop)
  have hF1 : 0 < trapezoidInverse a 1 - (2 - a * 1) / (2 - a) := by
    rw [MTTSHelp.trap_one a ha ha', mul_one, div_self (by linarith)]
    have : 0 < a * (1 - a) := mul_pos ha (by linarith)
    linarith
  have hev := hFc.eventually_const_lt hF1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨1 - ε, by linarith, ?_⟩
  intro b hb hb0 hb1
  have hinv := MTTSHelp.inv_eq a b ha ha' hb hb1
  refine ⟨MTTSHelp.cover_one a b ha ha' hb hb1, hinv, ?_⟩
  rw [hinv]
  have := hball (show dist b 1 < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  linarith
