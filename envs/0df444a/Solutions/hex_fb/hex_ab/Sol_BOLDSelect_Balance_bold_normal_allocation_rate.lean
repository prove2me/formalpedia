-- Prove2me | solution 1 for BOLDSelect.Balance.bold_normal_allocation_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:58:47.217566+00:00
-- url     : https://prove2.me/submissions/40e0b250-7eaf-41c7-9303-930219bab350

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_6f.hex_49.Thm_BOLDSelect_Balance_normal_balance_stability
import Theorems.hex_6a.hex_1d.Thm_BOLDSelect_Balance_bold_individual_balance_rate_gaussian
import Theorems.hex_29.hex_90.Thm_BOLDSelect_Balance_bold_normal_total_balance_proportions
import Theorems.hex_bc.hex_fd.Thm_BOLDSelect_Balance_bold_sampleMean_lil_rate_gaussian
import Theorems.hex_f2.hex_ef.Thm_BOLDSelect_Balance_bold_learns_normal_optimal_allocation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma w4_ratio (δ δ' d d' e : ℝ) (hδ' : δ' ≠ 0) (he0 : 0 ≤ e) (he : e ≤ |δ'| / 2)
    (hd : |d - δ| ≤ e) (hd' : |d' - δ'| ≤ e) :
    |d ^ 2 / d' ^ 2 - δ ^ 2 / δ' ^ 2| ≤ 12 * (|δ| + |δ'|) ^ 3 / δ' ^ 4 * e := by
  have hA : 0 < |δ'| := abs_pos.2 hδ'
  set A := |δ| + |δ'| with hAdef
  have hA0 : |δ'| ≤ A := by simp only [hAdef]; linarith [abs_nonneg δ]
  have hd'1 : |δ'| / 2 ≤ |d'| := by
    have := abs_sub_abs_le_abs_sub δ' d'
    rw [abs_sub_comm] at this; linarith
  have hd'0 : d' ≠ 0 := by intro h; rw [h, abs_zero] at hd'1; linarith
  have hd2 : δ' ^ 2 / 4 ≤ d' ^ 2 := by
    have : (|δ'| / 2) ^ 2 ≤ |d'| ^ 2 := pow_le_pow_left₀ (by positivity) hd'1 2
    rw [div_pow, sq_abs, sq_abs] at this; linarith
  have key : d ^ 2 / d' ^ 2 - δ ^ 2 / δ' ^ 2 =
      (d * δ' - δ * d') * (d * δ' + δ * d') / (d' ^ 2 * δ' ^ 2) := by
    field_simp; ring
  have hden : 0 < d' ^ 2 * δ' ^ 2 := by positivity
  rw [key, abs_div, abs_mul, abs_of_pos hden]
  have h1 : |d * δ' - δ * d'| ≤ e * A := by
    have : d * δ' - δ * d' = (d - δ) * δ' - δ * (d' - δ') := by ring
    rw [this]
    calc |(d - δ) * δ' - δ * (d' - δ')| ≤ |(d - δ) * δ'| + |δ * (d' - δ')| := abs_sub _ _
      _ = |d - δ| * |δ'| + |δ| * |d' - δ'| := by rw [abs_mul, abs_mul]
      _ ≤ e * |δ'| + |δ| * e := add_le_add (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))
      _ = e * A := by simp only [hAdef]; ring
  have h2 : |d * δ' + δ * d'| ≤ 3 * A ^ 2 := by
    have hd1 : |d| ≤ A := by
      have := abs_sub_abs_le_abs_sub d δ; simp only [hAdef]; linarith
    have hd2' : |d'| ≤ 2 * A := by
      have := abs_sub_abs_le_abs_sub d' δ'; linarith
    calc |d * δ' + δ * d'| ≤ |d * δ'| + |δ * d'| := abs_add_le _ _
      _ = |d| * |δ'| + |δ| * |d'| := by rw [abs_mul, abs_mul]
      _ ≤ A * A + A * (2 * A) := add_le_add (mul_le_mul hd1 hA0 (abs_nonneg _) (by positivity))
          (mul_le_mul (by simp only [hAdef]; linarith [abs_nonneg δ']) hd2' (abs_nonneg _) (by positivity))
      _ = 3 * A ^ 2 := by ring
  rw [div_le_iff₀ hden]
  have h3 : |d * δ' - δ * d'| * |d * δ' + δ * d'| ≤ e * A * (3 * A ^ 2) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 : δ' ^ 4 / 4 ≤ d' ^ 2 * δ' ^ 2 := by
    have := mul_le_mul_of_nonneg_right hd2 (sq_nonneg δ'); nlinarith
  have h5 : 12 * A ^ 3 / δ' ^ 4 * e * (δ' ^ 4 / 4) = e * A * (3 * A ^ 2) := by
    field_simp; ring
  have h6 : 0 ≤ 12 * A ^ 3 / δ' ^ 4 * e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h6]

lemma w4_h_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log (Real.log n) / n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => Real.log (Real.log n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      exact div_nonneg (Real.log_nonneg this) (by linarith)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log n by linarith)
      linarith
  have := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at this
  exact this

lemma w4_exp2 : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma w4_loglog (n : ℕ) (hn : 8 ≤ n) :
    Real.log 2 ≤ Real.log (Real.log n) ∧
      Real.log (Real.log (2 * n)) ≤ 2 * Real.log (Real.log n) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact w4_exp2.trans hn'
  have h1 : Real.log 2 ≤ Real.log (Real.log n) := Real.log_le_log (by norm_num) hlogn
  refine ⟨h1, ?_⟩
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have h3 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  calc Real.log (Real.log (2 * n)) ≤ Real.log (2 * Real.log n) := Real.log_le_log h3 h2
    _ = Real.log 2 + Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ 2 * Real.log (Real.log n) := by linarith

lemma s2_ratio3 (a b c η : ℝ) (ha : |a - 1| ≤ η) (hb : |b - 1| ≤ η) (hc : |c - 1| ≤ η)
    (hη : η ≤ 1 / 4) : |b * c / a - 1| ≤ 8 * η := by
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) ha
  have ha2 := abs_le.1 ha
  have hc2 := abs_le.1 hc
  have ha' : 3 / 4 ≤ a := by linarith
  have hapos : 0 < a := by linarith
  have e : b * c / a - 1 = (b * c - a) / a := by field_simp
  rw [e, abs_div, abs_of_pos hapos, div_le_iff₀ hapos]
  have hcabs : |c| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
  have h1 : |b * c - a| ≤ 13 / 4 * η := by
    have : b * c - a = (b - 1) * c + (c - 1) + (1 - a) := by ring
    rw [this]
    have k1 : |(b - 1) * c| ≤ η * (5 / 4) := by
      rw [abs_mul]; exact mul_le_mul hb hcabs (abs_nonneg _) hη0
    have k2 : |1 - a| ≤ η := by rw [abs_sub_comm]; exact ha
    calc |(b - 1) * c + (c - 1) + (1 - a)| ≤ |(b - 1) * c + (c - 1)| + |1 - a| := abs_add_le _ _
      _ ≤ |(b - 1) * c| + |c - 1| + |1 - a| := by gcongr; exact abs_add_le _ _
      _ ≤ η * (5 / 4) + η + η := by linarith
      _ = 13 / 4 * η := by ring
  have := mul_le_mul_of_nonneg_left ha' (by linarith : (0 : ℝ) ≤ 8 * η)
  linarith

set_option maxHeartbeats 1600000 in
lemma s2_path {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (μ : Fin M → ℝ) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (h1 : ∑ x, α x = 1)
    (h7 : α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ))
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y))
    (hconv : ∀ x, Tendsto (fun n => (sampleCount xs n x : ℝ) / n) atTop (𝓝 (α x)))
    (C : ℝ) (hlil : ∀ᶠ n : ℕ in atTop, ∀ x,
      |sampleMean θ0 w xs n x - μ x| ≤ C * Real.sqrt (Real.log (Real.log n) / n))
    (C5 : ℝ) (h5 : ∀ᶠ n : ℕ in atTop, ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      |((sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount xs n xstar + (s y : ℝ) / sampleCount xs n y)) /
          ((sampleMean θ0 w xs n z - sampleMean θ0 w xs n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount xs n xstar + (s z : ℝ) / sampleCount xs n z)) - 1|
        ≤ C5 * Real.sqrt (Real.log (Real.log n) / n))
    (C7 : ℝ) (hband : ∀ᶠ n : ℕ in atTop,
      |((sampleCount xs n xstar : ℝ) / n) ^ 2 / s xstar -
        ∑ x ∈ Finset.univ.erase xstar, ((sampleCount xs n x : ℝ) / n) ^ 2 / s x| ≤ C7 / n)
    (z : Fin M) (hz : z ≠ xstar) :
    ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x,
      |(sampleCount xs n x : ℝ) / n - α x| ≤ C' * Real.sqrt (Real.log (Real.log n) / n) := by
  classical
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  obtain ⟨K, r, hr, hstab⟩ := normal_balance_stability s hs μ xstar (fun x hx => (hxstar x hx).ne)
    α hα h1 h7 h8 z hz
  have hδne : ∀ x, x ≠ xstar → μ x - μ xstar ≠ 0 := fun x hx => sub_ne_zero.2 (hxstar x hx).ne
  set L : ℝ := ∑ x ∈ Finset.univ.erase xstar,
    12 * (|μ x - μ xstar| + |μ x - μ xstar|) ^ 3 / (μ x - μ xstar) ^ 4 with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg (fun x _ => by positivity)
  set C1 := |C| with hC1
  have hC10 : 0 ≤ C1 := abs_nonneg _
  set B1 := 2 * L * C1 + |C5| with hB1
  have hB10 : 0 ≤ B1 := by positivity
  set Bz := (μ z - μ xstar) ^ 2 / (s z : ℝ) with hBz
  have hBz0 : 0 ≤ Bz := by have := hsp z; positivity
  set hh : ℕ → ℝ := fun n => Real.sqrt (Real.log (Real.log n) / n) with hhdef
  have hh0 : ∀ n, 0 ≤ hh n := fun n => Real.sqrt_nonneg _
  have hT0 : ∀ a : ℝ, Tendsto (fun n => a * hh n) atTop (𝓝 0) := fun a => by
    have := w4_h_tendsto.const_mul a
    rw [mul_zero] at this; exact this
  have hev : ∀ᶠ n : ℕ in atTop,
      (∀ x, |(sampleCount xs n x : ℝ) / n - α x| < r) ∧ (∀ x, 0 < sampleCount xs n x) ∧
      (∀ x, x ≠ xstar → 2 * C1 * hh n < |μ x - μ xstar| / 2) ∧ B1 * hh n < 1 / 4 ∧ 8 ≤ n := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ((hT0 B1).eventually (gt_mem_nhds (by norm_num)))
        (eventually_ge_atTop 8))))
    · refine Filter.eventually_all.2 (fun x => ?_)
      filter_upwards [(Metric.tendsto_nhds.1 (hconv x)) r hr] with n hn
      rwa [Real.dist_eq] at hn
    · refine Filter.eventually_all.2 (fun x => ?_)
      have h1 := (hconv x).eventually (lt_mem_nhds (hα x))
      filter_upwards [h1, eventually_ge_atTop 1] with t ht ht1
      have htp : (0 : ℝ) < t := by exact_mod_cast ht1
      have : (0 : ℝ) < sampleCount xs t x := by
        have := mul_pos ht htp
        rwa [div_mul_cancel₀ _ htp.ne'] at this
      exact_mod_cast this
    · refine Filter.eventually_all.2 (fun x => ?_)
      by_cases hx : x = xstar
      · exact Filter.Eventually.of_forall (fun t h => absurd hx h)
      · have hpos : 0 < |μ x - μ xstar| / 2 := by have := abs_pos.2 (hδne x hx); positivity
        filter_upwards [(hT0 (2 * C1)).eventually (gt_mem_nhds hpos)] with t ht _ using ht
  refine ⟨|K| * (|C7| + (M : ℝ) * (Bz * (8 * B1))), ?_⟩
  filter_upwards [hev, hlil, h5, hband] with n hn hl h5n hbn
  obtain ⟨ha, hNpos, hsep, hB1n, hn8⟩ := hn
  intro x
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hnpos : (0 : ℝ) < n := by linarith
  have hNp : ∀ x, (0 : ℝ) < sampleCount xs n x := fun x => by exact_mod_cast hNpos x
  have hNle : ∀ x, (sampleCount xs n x : ℝ) ≤ n := by
    intro x
    have h := Finset.single_le_sum (f := fun x => sampleCount xs n x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    rw [sampleCount_sum] at h
    exact_mod_cast h
  have hstab' := hstab (fun x => (sampleCount xs n x : ℝ) / n) ha x
  -- residual 1
  have hr1 : |∑ x, (sampleCount xs n x : ℝ) / n - 1| = 0 := by
    rw [← Finset.sum_div]
    have : (∑ x, (sampleCount xs n x : ℝ)) = n := by exact_mod_cast sampleCount_sum xs n
    rw [this, div_self hnpos.ne', sub_self, abs_zero]
  -- 1/n ≤ hh n
  have hinv : 1 / (n : ℝ) ≤ hh n := by
    have hl2 := (w4_loglog n hn8).1
    have hl2' : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    simp only [hhdef]
    rw [show (1 : ℝ) / n = Real.sqrt ((1 / n) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hnpos]
    nlinarith
  have hr2 : |((sampleCount xs n xstar : ℝ) / n) ^ 2 / s xstar -
      ∑ x ∈ Finset.univ.erase xstar, ((sampleCount xs n x : ℝ) / n) ^ 2 / s x| ≤ |C7| * hh n := by
    refine hbn.trans ?_
    calc C7 / n ≤ |C7| / n := div_le_div_of_nonneg_right (le_abs_self _) hnpos.le
      _ = |C7| * (1 / n) := by ring
      _ ≤ |C7| * hh n := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  -- residual 3, term by term
  have hC : C * hh n ≤ C1 * hh n := mul_le_mul_of_nonneg_right (le_abs_self C) (hh0 n)
  have hd : ∀ y, |(sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar) - (μ y - μ xstar)| ≤
      2 * C1 * hh n := by
    intro y
    have a1 := hl y; have a2 := hl xstar
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith
  have hu : ∀ y, y ≠ xstar → |(sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar) ^ 2 /
      (μ y - μ xstar) ^ 2 - 1| ≤ B1 * hh n := by
    intro y hy
    have he0 : 0 ≤ 2 * C1 * hh n := by have := hh0 n; positivity
    have hw := w4_ratio (μ y - μ xstar) (μ y - μ xstar) _ (μ y - μ xstar) (2 * C1 * hh n)
      (hδne y hy) he0 (hsep y hy).le (hd y) (by rw [sub_self, abs_zero]; exact he0)
    rw [div_self (pow_ne_zero 2 (hδne y hy))] at hw
    have hLy : 12 * (|μ y - μ xstar| + |μ y - μ xstar|) ^ 3 / (μ y - μ xstar) ^ 4 ≤ L :=
      Finset.single_le_sum (f := fun y => 12 * (|μ y - μ xstar| + |μ y - μ xstar|) ^ 3 /
        (μ y - μ xstar) ^ 4) (fun y _ => by positivity)
        (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩)
    refine hw.trans ?_
    have k1 := mul_le_mul_of_nonneg_right hLy he0
    have k2 : 0 ≤ |C5| * hh n := mul_nonneg (abs_nonneg _) (hh0 n)
    have k3 : L * (2 * C1 * hh n) + |C5| * hh n = B1 * hh n := by simp only [hB1]; ring
    linarith
  have hdne : ∀ y, y ≠ xstar → sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar ≠ 0 := by
    intro y hy h0
    have := hd y
    rw [h0, zero_sub, abs_neg] at this
    linarith [hsep y hy, abs_nonneg (μ y - μ xstar)]
  have hterm : ∀ y ∈ Finset.univ.erase xstar,
      |(μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / ((sampleCount xs n xstar : ℝ) / n) +
          (s y : ℝ) / ((sampleCount xs n y : ℝ) / n)) -
        (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / ((sampleCount xs n xstar : ℝ) / n) +
          (s z : ℝ) / ((sampleCount xs n z : ℝ) / n))| ≤ Bz * (8 * B1 * hh n) := by
    intro y hy
    have hyx := Finset.ne_of_mem_erase hy
    set Gy := (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / ((sampleCount xs n xstar : ℝ) / n) +
          (s y : ℝ) / ((sampleCount xs n y : ℝ) / n)) with hGy
    set Gz := (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / ((sampleCount xs n xstar : ℝ) / n) +
          (s z : ℝ) / ((sampleCount xs n z : ℝ) / n)) with hGz
    have hGzpos : 0 < Gz := by
      have := hδne z hz; have := hsp xstar; have := hsp z; have := hNp xstar; have := hNp z
      simp only [hGz]; positivity
    have hGzle : Gz ≤ Bz := by
      simp only [hGz, hBz]
      have := hδne z hz; have := hsp xstar; have := hsp z; have := hNp xstar; have := hNp z
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have h1 : (s z : ℝ) ≤ (s z : ℝ) / ((sampleCount xs n z : ℝ) / n) := by
        rw [le_div_iff₀ (by positivity)]
        have := hNle z
        have : (sampleCount xs n z : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact this
        nlinarith
      have h2 : 0 ≤ (s xstar : ℝ) / ((sampleCount xs n xstar : ℝ) / n) := by positivity
      linarith
    have hratio : Gy / Gz =
        ((sampleMean θ0 w xs n z - sampleMean θ0 w xs n xstar) ^ 2 / (μ z - μ xstar) ^ 2) *
        (((sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount xs n xstar + (s y : ℝ) / sampleCount xs n y)) /
          ((sampleMean θ0 w xs n z - sampleMean θ0 w xs n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount xs n xstar + (s z : ℝ) / sampleCount xs n z))) /
        ((sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar) ^ 2 / (μ y - μ xstar) ^ 2) := by
      have := hδne z hz; have := hδne y hyx; have := hdne z hz; have := hdne y hyx
      have := hsp xstar; have := hsp z; have := hsp y
      have := hNp xstar; have := hNp z; have := hNp y
      simp only [hGy, hGz]
      field_simp
    have h3 := s2_ratio3 _ _ _ (B1 * hh n) (hu y hyx) (hu z hz)
      (by have := h5n y z hyx hz
          exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C5) (hh0 n) |>.trans
            (mul_le_mul_of_nonneg_right (by simp only [hB1]; have := mul_nonneg (mul_nonneg
              (show (0:ℝ) ≤ 2 by norm_num) hL0) hC10; linarith) (hh0 n))))
      hB1n.le
    rw [← hratio] at h3
    have e : Gy - Gz = Gz * (Gy / Gz - 1) := by field_simp
    rw [e, abs_mul, abs_of_pos hGzpos]
    calc Gz * |Gy / Gz - 1| ≤ Bz * |Gy / Gz - 1| := mul_le_mul_of_nonneg_right hGzle (abs_nonneg _)
      _ ≤ Bz * (8 * (B1 * hh n)) := mul_le_mul_of_nonneg_left h3 hBz0
      _ = Bz * (8 * B1 * hh n) := by ring
  have hr3 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hr3
  have hcard : ((Finset.univ.erase xstar).card : ℝ) ≤ M := by
    have := Finset.card_le_univ (Finset.univ.erase xstar)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hr3' : ((Finset.univ.erase xstar).card : ℝ) * (Bz * (8 * B1 * hh n)) ≤
      (M : ℝ) * (Bz * (8 * B1 * hh n)) :=
    mul_le_mul_of_nonneg_right hcard (by have := hh0 n; positivity)
  set Rp := |∑ x, (sampleCount xs n x : ℝ) / n - 1| +
      |((sampleCount xs n xstar : ℝ) / n) ^ 2 / s xstar -
        ∑ x ∈ Finset.univ.erase xstar, ((sampleCount xs n x : ℝ) / n) ^ 2 / s x| +
      ∑ x ∈ Finset.univ.erase xstar,
        |(μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / ((sampleCount xs n xstar : ℝ) / n) +
            (s x : ℝ) / ((sampleCount xs n x : ℝ) / n)) -
          (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / ((sampleCount xs n xstar : ℝ) / n) +
            (s z : ℝ) / ((sampleCount xs n z : ℝ) / n))| with hRpdef
  have hRp : Rp ≤ (|C7| + (M : ℝ) * (Bz * (8 * B1))) * hh n := by
    have e : (|C7| + (M : ℝ) * (Bz * (8 * B1))) * hh n =
        |C7| * hh n + (M : ℝ) * (Bz * (8 * B1 * hh n)) := by ring
    rw [e, hRpdef, hr1]
    linarith
  have hRp0 : 0 ≤ Rp := by simp only [hRpdef]; positivity
  calc |(sampleCount xs n x : ℝ) / n - α x| ≤ K * Rp := hstab'
    _ ≤ |K| * Rp := mul_le_mul_of_nonneg_right (le_abs_self K) hRp0
    _ ≤ |K| * ((|C7| + (M : ℝ) * (Bz * (8 * B1))) * hh n) :=
        mul_le_mul_of_nonneg_left hRp (abs_nonneg _)
    _ = |K| * (|C7| + (M : ℝ) * (Bz * (8 * B1))) * hh n := by ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) ∧
      ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Fin M,
        |(sampleCount (fun m => X m ω) n x : ℝ) / n - α x| ≤
          C * Real.sqrt (Real.log (Real.log n) / n) := by
  obtain ⟨α, hα, h1, h7, h8, hconv⟩ := bold_learns_normal_optimal_allocation hM P Fam s hs hFam μ hμ
    xstar hxstar W hW θ0 X hX
  refine ⟨α, hα, h1, h7, h8, ?_⟩
  have hlil := bold_sampleMean_lil_rate_gaussian hM P Fam s hs hFam μ hμ W hW θ0 X hX
  have h5 := bold_individual_balance_rate_gaussian hM P Fam s hs hFam μ hμ xstar hxstar W hW θ0 X hX
  have hband := bold_normal_total_balance_proportions hM P Fam s hs hFam μ hμ xstar hxstar W hW
    θ0 X hX
  obtain ⟨z, hz⟩ : ∃ z : Fin M, z ≠ xstar := by
    by_cases h : xstar = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
  filter_upwards [hconv, hlil, h5, hband] with ω a1 a2 a3 a4
  obtain ⟨C, hC⟩ := a2
  obtain ⟨C5, hC5⟩ := a3
  obtain ⟨C7, hC7⟩ := a4
  exact s2_path s hs μ xstar hxstar θ0 (fun x k => W x k ω) (fun m => X m ω) α hα h1 h7 h8 a1
    C hC C5 hC5 C7 hC7 z hz


