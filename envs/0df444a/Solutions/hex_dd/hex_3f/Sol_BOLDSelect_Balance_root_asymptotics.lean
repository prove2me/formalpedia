-- Prove2me | solution 1 for BOLDSelect.Balance.root_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:54:56.028908+00:00
-- url     : https://prove2.me/submissions/e0e126f6-eca1-4ce6-8b1f-2167e3b70e5b

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_f1.hex_92.Thm_BOLDSelect_Balance_rateD_abs_le_of_mem_uIcc
import Theorems.hex_fb.hex_46.Thm_BOLDSelect_Balance_rateI_toReal_le_of_le_of_le_mean
import Theorems.hex_7a.hex_31.Thm_BOLDSelect_Balance_rateI_toReal_le_of_mean_le_of_le
import Theorems.hex_de.hex_9a.Thm_BOLDSelect_Balance_rateI_toReal_pos_of_ne

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA3 : Assumption3 Fam) (z y : Fin M)
    (hμy : μ y ∈ Ioo (a y) (b y)) (p : ℝ) (hP : IsProbabilityMeasure (Fam z p)) (hp : p ∈ Θ z)
    (hne : p ≠ μ y) (K : ℕ) (N : ℕ → ℕ) (t u : ℕ → ℝ) (ht : ∀ n, t n ∈ Θ y)
    (hN : Tendsto N atTop atTop) (htl : Tendsto t atTop (𝓝 (μ y)))
    (hu : ∀ᶠ n in atTop, u n ∈ uIcc (t n) p ∧
      (N n : ℝ) * rateD Fam y (u n) (t n) + (K : ℝ) * rateD Fam z (u n) p = 0) :
    Tendsto (fun n => u n - t n) atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (rateI Fam z (u n) p).toReal := by
  obtain ⟨hint, hmean⟩ := hΘ.2.1 z p hp
  have hd : 0 < |p - μ y| := abs_pos.2 (sub_ne_zero.2 hne)
  set r := min (|p - μ y| / 2) (min ((μ y - a y) / 2) ((b y - μ y) / 2)) with hr
  have hr1 := min_le_left (|p - μ y| / 2) (min ((μ y - a y) / 2) ((b y - μ y) / 2))
  have hr2 := min_le_right (|p - μ y| / 2) (min ((μ y - a y) / 2) ((b y - μ y) / 2))
  have hr3 := min_le_left ((μ y - a y) / 2) ((b y - μ y) / 2)
  have hr4 := min_le_right ((μ y - a y) / 2) ((b y - μ y) / 2)
  have hrle : r ≤ |p - μ y| / 2 := hr1
  have hra : r ≤ (μ y - a y) / 2 := hr2.trans hr3
  have hrb : r ≤ (b y - μ y) / 2 := hr2.trans hr4
  have hrpos : 0 < r := lt_min (by linarith) (lt_min (by linarith [hμy.1]) (by linarith [hμy.2]))
  have hwm : μ y - r ∈ Ioo (a y) (b y) := ⟨by linarith, by linarith [hμy.2]⟩
  have hwp : μ y + r ∈ Ioo (a y) (b y) := ⟨by linarith [hμy.1], by linarith⟩
  have HΘ : ∀ s ∈ Ioo (a y) (b y), s ∈ Θ y := fun s hs => (hΘ.1 y).2.2.1 (Ioo_subset_Icc_self hs)
  have hdomz : ∀ s ∈ Θ y, ∀ v ∈ uIcc s p, (v, p) ∈ effDom Fam z := fun s hs v hv =>
    hΘ.2.2 z y p hp s hs v (by rwa [uIcc_comm])
  set B := |rateD Fam z (μ y - r) p| + |rateD Fam z (μ y + r) p|
  -- eventually the plug-in mean is within `r/2` of the true mean
  have hnear : ∀ᶠ n in atTop, |t n - μ y| < r / 2 := by
    have := (Metric.tendsto_nhds.1 htl) (r / 2) (by linarith)
    filter_upwards [this] with n hn
    rwa [Real.dist_eq] at hn
  -- uniform bound on the derivative of the frozen rate along the segment
  have hB : ∀ s, |s - μ y| < r / 2 → s ∈ Θ y → ∀ v ∈ uIcc s p, |rateD Fam z v p| ≤ B := by
    intro s hs hsΘ v hv
    have hab := abs_lt.1 hs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have habs : |p - μ y| = μ y - p := by rw [abs_of_neg (by linarith)]; ring
      have hv' : v ∈ uIcc (μ y + r) p := by
        rw [uIcc_of_ge (by linarith : p ≤ μ y + r)]
        rw [uIcc_of_ge (by linarith : p ≤ s)] at hv
        exact ⟨hv.1, by linarith [hv.2]⟩
      have := rateD_abs_le_of_mem_uIcc Fam z p (μ y + r) v hP hint hmean
        (hdomz _ (HΘ _ hwp)) hv'
      linarith [abs_nonneg (rateD Fam z (μ y - r) p)]
    · have habs : |p - μ y| = p - μ y := abs_of_pos (by linarith)
      have hv' : v ∈ uIcc (μ y - r) p := by
        rw [uIcc_of_le (by linarith : μ y - r ≤ p)]
        rw [uIcc_of_le (by linarith : s ≤ p)] at hv
        exact ⟨by linarith [hv.1], hv.2⟩
      have := rateD_abs_le_of_mem_uIcc Fam z p (μ y - r) v hP hint hmean
        (hdomz _ (HΘ _ hwm)) hv'
      linarith [abs_nonneg (rateD Fam z (μ y + r) p)]
  -- the root approaches the plug-in mean
  have hclose : ∀ ε > 0, ∀ᶠ n in atTop, |u n - t n| ≤ ε := by
    intro ε hε
    obtain ⟨c, hc, h1⟩ := hA1 y ε hε
    have hNbig : ∀ᶠ n in atTop, (K : ℝ) * B < (N n : ℝ) * c := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
      filter_upwards [this.eventually_gt_atTop ((K : ℝ) * B / c)] with n hn
      simp only [Function.comp] at hn
      rwa [div_lt_iff₀ hc] at hn
    filter_upwards [hu, hnear, hNbig] with n hun' hn hNb
    obtain ⟨hun, heq⟩ := hun'
    by_contra hgt
    push Not at hgt
    have hab := abs_lt.1 hn
    have htH : t n ∈ Icc (a y) (b y) := ⟨by linarith [hwm.1], by linarith [hwp.2]⟩
    have hdy : (u n, t n) ∈ effDom Fam y := hΘ.2.2 y z (t n) (ht n) p hp (u n) hun
    have hc1 := (h1 (t n) htH (u n) hgt).2 hdy
    have hbz := hB (t n) hn (ht n) (u n) hun
    have : (N n : ℝ) * |rateD Fam y (u n) (t n)| = (K : ℝ) * |rateD Fam z (u n) p| := by
      have e : (N n : ℝ) * rateD Fam y (u n) (t n) = -((K : ℝ) * rateD Fam z (u n) p) := by
        linarith
      have := congrArg abs e
      rwa [abs_mul, abs_neg, abs_mul, Nat.abs_cast, Nat.abs_cast] at this
    have hK : (K : ℝ) * |rateD Fam z (u n) p| ≤ K * B :=
      mul_le_mul_of_nonneg_left hbz (Nat.cast_nonneg _)
    have hNc : (N n : ℝ) * c ≤ N n * |rateD Fam y (u n) (t n)| :=
      mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg _)
    linarith
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hclose (ε / 2) (by linarith)] with n hn
    rw [Real.dist_eq, sub_zero]; linarith
  · set c0 := min (rateI Fam z (μ y - r) p).toReal (rateI Fam z (μ y + r) p).toReal
    have hne1 : μ y - r ≠ p := by
      intro h; rw [← h] at hrle; simp at hrle; rw [abs_of_pos hrpos] at hrle; linarith
    have hne2 : μ y + r ≠ p := by
      intro h; rw [← h] at hrle; simp at hrle; rw [abs_of_pos hrpos] at hrle; linarith
    have hc0 : 0 < c0 := lt_min
      (rateI_toReal_pos_of_ne Fam μ Θ a b hΘ hA1 hA3 z y p _ hP hp hwm hne1)
      (rateI_toReal_pos_of_ne Fam μ Θ a b hΘ hA1 hA3 z y p _ hP hp hwp hne2)
    refine ⟨c0, hc0, ?_⟩
    filter_upwards [hu, hnear, hclose (r / 2) (by linarith)] with n hun' hn hcl
    have hun := hun'.1
    have hab := abs_lt.1 hn
    have hab2 := abs_le.1 hcl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- p < μ y: the root lies in [p, μ y + r) ... use right monotonicity at μ y - r
      have hpl : p ≤ μ y - r := by
        have : |p - μ y| = μ y - p := by rw [abs_of_neg (by linarith)]; ring
        linarith
      have hle : p ≤ t n := by linarith
      rw [uIcc_of_ge hle] at hun
      have hdm : ∀ v ∈ Icc p (u n), (v, p) ∈ effDom Fam z := by
        intro v hv
        apply hdomz (t n) (ht n) v
        rw [uIcc_of_ge hle]; exact ⟨hv.1, hv.2.trans hun.2⟩
      have := rateI_toReal_le_of_mean_le_of_le Fam z p (u n) (μ y - r) hP hint hmean hpl
        (by linarith) hdm
      linarith [min_le_left (rateI Fam z (μ y - r) p).toReal (rateI Fam z (μ y + r) p).toReal]
    · have hpl : μ y + r ≤ p := by
        have : |p - μ y| = p - μ y := abs_of_pos (by linarith)
        linarith
      have hle : t n ≤ p := by linarith
      rw [uIcc_of_le hle] at hun
      have hdm : ∀ v ∈ Icc (u n) p, (v, p) ∈ effDom Fam z := by
        intro v hv
        apply hdomz (t n) (ht n) v
        rw [uIcc_of_le hle]; exact ⟨hun.1.trans hv.1, hv.2⟩
      have := rateI_toReal_le_of_le_of_le_mean Fam z p (u n) (μ y + r) hP hint hmean
        (by linarith) hpl hdm
      linarith [min_le_right (rateI Fam z (μ y - r) p).toReal (rateI Fam z (μ y + r) p).toReal]

