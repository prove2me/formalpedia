-- Prove2me | solution 1 for FeinbergLiang.ACOE.uRel_equicontinuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:26:47.413279+00:00
-- url     : https://prove2.me/submissions/1474da45-22ea-4ebb-b040-0bd0bd98474f

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_4c.hex_6f.Thm_FeinbergLiang_ACOE_inventory_discounted_structure
import Theorems.hex_ec.hex_5a.Thm_FeinbergLiang_ACOE_inventory_uniform_bounds
import Theorems.hex_78.hex_15.Thm_FeinbergLiang_ACOE_vDisc_stationary_eq
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic

open MeasureTheory Filter Topology Set

namespace FLA_EQ

lemma ae_nonneg_of {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) : ∀ᵐ d ∂μ, 0 ≤ d := by
  have := (measure_eq_zero_iff_ae_notMem).1 hμ0
  filter_upwards [this] with d hd
  simpa using hd

lemma rc_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Iio 0) = 0)
    (L : ℝ → ℝ) (c β s η ε1 C : ℝ) (hc : 0 ≤ c) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 ≤ η)
    (hp0lt : μ.real {0} < 1)
    (u : ℝ → ℝ) (hu : Continuous u)
    (hlin : ∀ x, x ≤ s → u x = u s + c * (s - x))
    (hint : ∀ z, Integrable (fun d => u (z - d)) μ)
    (κ : ℝ) (heq : ∀ z, s ≤ z → u z = L z + β * ∫ d, u (z - d) ∂μ + κ)
    (hL : ∀ y, s ≤ y → y ≤ s + η → |L y - L s| ≤ ε1)
    (hC : ∀ x y, s - η ≤ x → x ≤ s + η → s - η ≤ y → y ≤ s + η → |u x - u y| ≤ C) :
    ∀ y, s ≤ y → y ≤ s + η →
      |u y - u s| ≤ (ε1 + c * η + C * μ.real (Ioo 0 η)) / (1 - μ.real {0}) := by
  have hC0 : 0 ≤ C := by
    have := hC s s (by linarith) (by linarith) (by linarith) (by linarith)
    simpa using this
  obtain ⟨ys, hys, hmax⟩ := (isCompact_Icc (a := s) (b := s + η)).exists_isMaxOn
    (nonempty_Icc.2 (by linarith)) ((by fun_prop : Continuous fun x => |u x - u s|).continuousOn)
  set A := |u ys - u s| with hA
  set p0 := μ.real {0}
  have hp0 : 0 ≤ p0 := measureReal_nonneg
  have claim : ∀ y, s ≤ y → y ≤ s + η →
      |u y - u s| ≤ ε1 + (p0 * A + C * μ.real (Ioo 0 η) + c * η) := by
    intro y hy1 hy2
    have e1 := heq y hy1
    have e2 := heq s le_rfl
    set g : ℝ → ℝ := fun d => u (y - d) - u (s - d) with hg
    have hgi : Integrable g μ := (hint y).sub (hint s)
    have hdiff : u y - u s = (L y - L s) + β * ∫ d, g d ∂μ := by
      rw [hg, integral_sub (hint y) (hint s)]
      linarith
    set h : ℝ → ℝ := fun d => ({0} : Set ℝ).indicator (fun _ => A) d +
      (Ioo 0 η).indicator (fun _ => C) d + c * η with hh
    have hhi : Integrable h μ := by
      refine ((Integrable.indicator (integrable_const A) (measurableSet_singleton 0)).add
        (Integrable.indicator (integrable_const C) measurableSet_Ioo)).add (integrable_const _)
    have hint_h : ∫ d, h d ∂μ = p0 * A + C * μ.real (Ioo 0 η) + c * η := by
      have i1 := Integrable.indicator (integrable_const (μ := μ) A) (measurableSet_singleton (0:ℝ))
      have i2 := Integrable.indicator (integrable_const (μ := μ) C) (measurableSet_Ioo (a := (0:ℝ)) (b := η))
      rw [hh]
      show ∫ d, ({0} : Set ℝ).indicator (fun _ => A) d + (Ioo 0 η).indicator (fun _ => C) d + c * η ∂μ = _
      have i12 : Integrable (fun d => ({0} : Set ℝ).indicator (fun _ => A) d +
          (Ioo 0 η).indicator (fun _ => C) d) μ := i1.add i2
      rw [integral_add i12 (integrable_const _), integral_add i1 i2,
        integral_indicator_const _ (measurableSet_singleton 0),
        integral_indicator_const _ measurableSet_Ioo, integral_const]
      simp [smul_eq_mul, p0]
      ring
    have hgb : ∀ᵐ d ∂μ, ‖g d‖ ≤ h d := by
      filter_upwards [ae_nonneg_of hμ0] with d hd
      rw [Real.norm_eq_abs, hg, hh]
      simp only
      have hA0 : 0 ≤ A := abs_nonneg _
      rcases eq_or_lt_of_le hd with h0 | hpos
      · subst h0
        have : |u y - u s| ≤ A := hmax ⟨hy1, hy2⟩
        simp only [sub_zero, indicator_of_mem (mem_singleton (0:ℝ))]
        have : (Ioo (0:ℝ) η).indicator (fun _ => C) 0 = 0 := by simp
        rw [this]
        nlinarith [mul_nonneg hc hη]
      · have hne : d ∉ ({0} : Set ℝ) := by simp; linarith
        rw [indicator_of_notMem hne]
        by_cases hdy : d < y - s
        · have hm : d ∈ Ioo 0 η := ⟨hpos, by linarith⟩
          rw [indicator_of_mem hm]
          have := hC (y - d) (s - d) (by linarith) (by linarith) (by linarith) (by linarith)
          nlinarith [mul_nonneg hc hη]
        · push Not at hdy
          have e3 := hlin (y - d) (by linarith)
          have e4 := hlin (s - d) (by linarith)
          rw [e3, e4]
          have : |u s + c * (s - (y - d)) - (u s + c * (s - (s - d)))| = c * (y - s) := by
            rw [show u s + c * (s - (y - d)) - (u s + c * (s - (s - d))) = -(c * (y - s)) by ring,
              abs_neg, abs_of_nonneg (mul_nonneg hc (by linarith))]
          rw [this]
          have : 0 ≤ (Ioo (0:ℝ) η).indicator (fun _ => C) d :=
            indicator_nonneg (fun _ _ => hC0) _
          nlinarith [mul_le_mul_of_nonneg_left (show y - s ≤ η by linarith) hc]
    have hI : |∫ d, g d ∂μ| ≤ p0 * A + C * μ.real (Ioo 0 η) + c * η := by
      rw [← hint_h]
      calc |∫ d, g d ∂μ| = ‖∫ d, g d ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ d, ‖g d‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ d, h d ∂μ := integral_mono_ae hgi.norm hhi hgb
    have hX0 : 0 ≤ p0 * A + C * μ.real (Ioo 0 η) + c * η := by
      have : 0 ≤ A := abs_nonneg _
      positivity
    rw [hdiff]
    calc |L y - L s + β * ∫ d, g d ∂μ| ≤ |L y - L s| + |β * ∫ d, g d ∂μ| := abs_add_le _ _
      _ ≤ ε1 + β * (p0 * A + C * μ.real (Ioo 0 η) + c * η) := by
          gcongr
          · exact hL y hy1 hy2
          · rw [abs_mul, abs_of_nonneg hβ0]
            exact mul_le_mul_of_nonneg_left hI hβ0
      _ ≤ ε1 + (p0 * A + C * μ.real (Ioo 0 η) + c * η) := by
          gcongr
          nlinarith
  have hAb : A ≤ (ε1 + c * η + C * μ.real (Ioo 0 η)) / (1 - p0) := by
    have := claim ys hys.1 hys.2
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  intro y hy1 hy2
  exact le_trans (hmax ⟨hy1, hy2⟩) hAb

lemma left_bound (u : ℝ → ℝ) (c s η ω0 : ℝ) (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hlin : ∀ x, x ≤ s → u x = u s + c * (s - x))
    (hrc : ∀ y, s ≤ y → y ≤ s + η → |u y - u s| ≤ ω0) :
    ∀ w z, w ≤ z → z - w ≤ η → w ≤ s → |u z - u w| ≤ ω0 + c * η := by
  have hω0 : 0 ≤ ω0 := le_trans (abs_nonneg _) (hrc s le_rfl (by linarith))
  intro w z hwz hzw hws
  have ew := hlin w hws
  by_cases hzs : z ≤ s
  · have ez := hlin z hzs
    rw [ez, ew, show u s + c * (s - z) - (u s + c * (s - w)) = -(c * (z - w)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hc (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_left hzw hc]
  · push Not at hzs
    have h1 := hrc z hzs.le (by linarith)
    calc |u z - u w| = |(u z - u s) + c * (w - s)| := by rw [ew]; congr 1; ring
      _ ≤ |u z - u s| + |c * (w - s)| := abs_add_le _ _
      _ ≤ ω0 + c * η := by
          gcongr
          rw [show c * (w - s) = -(c * (s - w)) by ring, abs_neg, abs_of_nonneg (mul_nonneg hc (by linarith))]
          exact mul_le_mul_of_nonneg_left (by linarith) hc

lemma right_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Iio 0) = 0)
    (L : ℝ → ℝ) (β s Z η' ε1 ω1 δ : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε1 : 0 ≤ ε1)
    (hω1 : 0 ≤ ω1) (hδ : 0 < δ) (hp : 0 < μ.real (Ici δ)) (hη' : 0 ≤ η') (hsZ : s ≤ Z)
    (u : ℝ → ℝ) (hu : Continuous u)
    (hint : ∀ z, Integrable (fun d => u (z - d)) μ)
    (κ : ℝ) (heq : ∀ z, s ≤ z → u z = L z + β * ∫ d, u (z - d) ∂μ + κ)
    (hL : ∀ z, s ≤ z → z ≤ Z → |L (z + η') - L z| ≤ ε1)
    (hleft : ∀ w, w < s → |u (w + η') - u w| ≤ ω1) :
    ∀ z, s ≤ z → z ≤ Z →
      |u (z + η') - u z| ≤ ε1 * ((z - s) / (δ * μ.real (Ici δ)) + 1 / μ.real (Ici δ) + 1) + ω1 := by
  set p := μ.real (Ici δ) with hpdef
  set Φ : ℝ → ℝ := fun w => if w < s then ω1 else ε1 * ((w - s) / (δ * p) + 1 / p + 1) + ω1
    with hΦ
  set e : ℝ → ℝ := fun w => |u (w + η') - u w| - (ε1 * ((w - s) / (δ * p) + 1 / p + 1) + ω1)
    with he
  have hec : Continuous e := by
    rw [he]; fun_prop (disch := positivity)
  obtain ⟨zs, hzs, hmax⟩ := (isCompact_Icc (a := s) (b := Z)).exists_isMaxOn
    (nonempty_Icc.2 hsZ) hec.continuousOn
  set M := max (e zs) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hΦge : ∀ z, s ≤ z → ε1 ≤ ε1 * ((z - s) / (δ * p) + 1 / p + 1) + ω1 := by
    intro z hz
    have : 0 ≤ (z - s) / (δ * p) := div_nonneg (by linarith) (by positivity)
    have : 0 ≤ 1 / p := by positivity
    nlinarith
  have H1 : ∀ w, w ≤ Z → |u (w + η') - u w| ≤ Φ w + M := by
    intro w hw
    by_cases hws : w < s
    · simp only [hΦ, if_pos hws]; linarith [hleft w hws]
    · push Not at hws
      simp only [hΦ, if_neg (not_lt.2 hws)]
      have := hmax ⟨hws, hw⟩
      simp only [he, mem_ofPred_eq] at this
      have h2 : e zs ≤ M := le_max_left _ _
      simp only [he] at h2
      linarith
  have H2 : ∀ z, s ≤ z → ∀ d, 0 ≤ d →
      Φ (z - d) ≤ Φ z - (Ici δ).indicator (fun _ => ε1 / p) d := by
    intro z hz d hd
    have hΦz : Φ z = ε1 * ((z - s) / (δ * p) + 1 / p + 1) + ω1 := by
      simp only [hΦ, if_neg (not_lt.2 hz)]
    rw [hΦz]
    have hind : (Ici δ).indicator (fun _ => ε1 / p) d ≤ ε1 / p := by
      by_cases hdδ : d ∈ Ici δ
      · rw [indicator_of_mem hdδ]
      · rw [indicator_of_notMem hdδ]; positivity
    by_cases hzd : z - d < s
    · simp only [hΦ, if_pos hzd]
      have : 0 ≤ (z - s) / (δ * p) := div_nonneg (by linarith) (by positivity)
      have : ε1 * (1 / p) = ε1 / p := by ring
      nlinarith
    · push Not at hzd
      simp only [hΦ, if_neg (not_lt.2 hzd)]
      have key : ε1 * ((z - d - s) / (δ * p) + 1 / p + 1) =
          ε1 * ((z - s) / (δ * p) + 1 / p + 1) - ε1 * (d / (δ * p)) := by
        field_simp; ring
      rw [key]
      by_cases hdδ : d ∈ Ici δ
      · rw [indicator_of_mem hdδ]
        have : δ ≤ d := hdδ
        have : ε1 / p ≤ ε1 * (d / (δ * p)) := by
          rw [show ε1 * (d / (δ * p)) = (ε1 / p) * (d / δ) by field_simp]
          have : 1 ≤ d / δ := by rw [le_div_iff₀ hδ]; linarith
          have : 0 ≤ ε1 / p := by positivity
          nlinarith
        linarith
      · rw [indicator_of_notMem hdδ]
        have : 0 ≤ ε1 * (d / (δ * p)) := by positivity
        linarith
  have H3 : ∀ z, s ≤ z → z ≤ Z → |u (z + η') - u z| ≤ Φ z + β * M := by
    intro z hz hzZ
    have hΦz : Φ z = ε1 * ((z - s) / (δ * p) + 1 / p + 1) + ω1 := by
      simp only [hΦ, if_neg (not_lt.2 hz)]
    have e1 := heq (z + η') (by linarith)
    have e2 := heq z hz
    set g : ℝ → ℝ := fun d => u (z - d + η') - u (z - d) with hg
    have hgi : Integrable g μ := by
      have : g = fun d => u (z + η' - d) - u (z - d) := by
        funext d; simp only [hg]; ring_nf
      rw [this]; exact (hint _).sub (hint z)
    have hdiff : u (z + η') - u z = (L (z + η') - L z) + β * ∫ d, g d ∂μ := by
      have : ∫ d, g d ∂μ = ∫ d, u (z + η' - d) ∂μ - ∫ d, u (z - d) ∂μ := by
        rw [← integral_sub (hint _) (hint z)]
        congr 1; funext d; simp only [hg]; ring_nf
      rw [this]; linarith
    set h : ℝ → ℝ := fun d => (Φ z + M) - (Ici δ).indicator (fun _ => ε1 / p) d with hh
    have hind_i : Integrable (fun d => (Ici δ).indicator (fun _ => ε1 / p) d) μ :=
      Integrable.indicator (integrable_const _) measurableSet_Ici
    have hhi : Integrable h μ := (integrable_const _).sub hind_i
    have hint_h : ∫ d, h d ∂μ = Φ z + M - ε1 := by
      rw [hh, integral_sub (integrable_const _) hind_i, integral_const,
        integral_indicator_const _ measurableSet_Ici]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      rw [← hpdef]; field_simp
    have hgb : ∀ᵐ d ∂μ, ‖g d‖ ≤ h d := by
      filter_upwards [ae_nonneg_of hμ0] with d hd
      rw [Real.norm_eq_abs]
      have a1 := H1 (z - d) (by linarith)
      have a2 := H2 z hz d hd
      simp only [hg, hh]
      linarith
    have hI : |∫ d, g d ∂μ| ≤ Φ z + M - ε1 := by
      rw [← hint_h]
      calc |∫ d, g d ∂μ| = ‖∫ d, g d ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ d, ‖g d‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ d, h d ∂μ := integral_mono_ae hgi.norm hhi hgb
    have hge := hΦge z hz
    rw [hdiff]
    calc |L (z + η') - L z + β * ∫ d, g d ∂μ|
        ≤ |L (z + η') - L z| + |β * ∫ d, g d ∂μ| := abs_add_le _ _
      _ ≤ ε1 + β * (Φ z + M - ε1) := by
          gcongr
          · exact hL z hz hzZ
          · rw [abs_mul, abs_of_nonneg hβ0]
            exact mul_le_mul_of_nonneg_left hI hβ0
      _ ≤ Φ z + β * M := by rw [hΦz]; nlinarith
  have hzsle : e zs ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hMe : M = e zs := max_eq_left hpos.le
    have := H3 zs hzs.1 hzs.2
    have hΦzs : Φ zs = ε1 * ((zs - s) / (δ * p) + 1 / p + 1) + ω1 := by
      simp only [hΦ, if_neg (not_lt.2 hzs.1)]
    simp only [he] at hMe
    rw [hΦzs] at this
    nlinarith
  intro z hz hzZ
  have := hmax ⟨hz, hzZ⟩
  simp only [he, mem_ofPred_eq] at this
  linarith

lemma p0_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : 0 < μ (Ioi 0)) :
    μ.real {0} < 1 := by
  have hdisj : Disjoint ({0} : Set ℝ) (Ioi 0) := by
    rw [Set.disjoint_singleton_left]; simp
  have h1 : μ ({0} ∪ Ioi 0) ≤ 1 := prob_le_one
  rw [measure_union hdisj measurableSet_Ioi] at h1
  have hfin : μ {0} ≠ ⊤ := measure_ne_top _ _
  have h2 : μ {0} < 1 := by
    have : μ {0} + μ (Ioi 0) ≤ 1 := h1
    by_contra hc
    push Not at hc
    have : 1 + μ (Ioi 0) ≤ 1 := le_trans (add_le_add_left hc _) this
    have : μ (Ioi 0) ≤ 0 := by
      have h := this
      rw [← add_zero (1 : ENNReal)] at h
      exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (by simpa using h)
    exact absurd hpos (not_lt.2 this)
  rw [measureReal_def]
  calc (μ {0}).toReal < (1 : ENNReal).toReal := by
        exact (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).2 h2
    _ = 1 := by simp

lemma exists_delta (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : 0 < μ (Ioi 0)) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < μ.real (Ici δ) := by
  have hU : Ioi (0:ℝ) = ⋃ n : ℕ, Ici (1 / ((n:ℝ) + 1)) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ici]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
  by_contra hne
  push Not at hne
  have : μ (Ioi 0) = 0 := by
    rw [hU, measure_iUnion_null_iff]
    intro n
    have h := hne (1 / ((n:ℝ) + 1)) (by positivity)
    have h0 : μ.real (Ici (1 / ((n:ℝ) + 1))) = 0 := le_antisymm h measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact h0
    · exact absurd h0 (measure_ne_top _ _)
  rw [this] at hpos; exact lt_irrefl _ hpos

lemma small_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (ht : 0 < t) :
    ∃ k : ℕ, μ.real (Ioo 0 (1 / ((k:ℝ) + 1))) ≤ t := by
  have hanti : Antitone (fun k : ℕ => Ioo (0:ℝ) (1 / ((k:ℝ) + 1))) := by
    intro i j hij x hx
    refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
    gcongr
  have hI : (⋂ k : ℕ, Ioo (0:ℝ) (1 / ((k:ℝ) + 1))) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false]
    intro h
    have hx := (h 0).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    exact absurd (h n).2 (not_lt.2 hn.le)
  have ht' := tendsto_measure_iInter_atTop (μ := μ) (fun k => measurableSet_Ioo.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hI, measure_empty] at ht'
  have := (tendsto_order.1 ht').2 (ENNReal.ofReal t) (by simpa using ht)
  obtain ⟨k, hk⟩ := this.exists
  refine ⟨k, ?_⟩
  rw [measureReal_def]
  have : μ (Ioo 0 (1 / ((k:ℝ) + 1))) ≤ ENNReal.ofReal t := hk.le
  calc (μ (Ioo 0 (1 / ((k:ℝ) + 1)))).toReal ≤ (ENNReal.ofReal t).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    _ = t := ENNReal.toReal_ofReal ht.le

lemma key_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Iio 0) = 0)
    (hp0 : μ.real {0} < 1) (L : ℝ → ℝ) (c b β s : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hsb1 : -b ≤ s) (hsb2 : s ≤ b)
    (u : ℝ → ℝ) (hu : Continuous u)
    (hlin : ∀ x, x ≤ s → u x = u s + c * (s - x))
    (hint : ∀ z, Integrable (fun d => u (z - d)) μ)
    (κ : ℝ) (heq : ∀ z, s ≤ z → u z = L z + β * ∫ d, u (z - d) ∂μ + κ)
    (Z : ℝ) (hZb : b + 1 ≤ Z) (C : ℝ) (hC : ∀ x y, |x| ≤ Z + 2 → |y| ≤ Z + 2 → |u x - u y| ≤ C)
    (δ : ℝ) (hδ : 0 < δ) (hp : 0 < μ.real (Ici δ)) (ε1 η δL : ℝ) (hε1 : 0 < ε1) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hηL : η < δL)
    (hLuc : ∀ x ∈ Icc (-(Z + 3)) (Z + 3), ∀ y ∈ Icc (-(Z + 3)) (Z + 3),
      dist x y < δL → dist (L x) (L y) < ε1) :
    ∀ z1 z2, z1 ≤ z2 → z2 - z1 < η → |z1| ≤ Z →
      |u z2 - u z1| ≤ ε1 * ((Z + b) / (δ * μ.real (Ici δ)) + 1 / μ.real (Ici δ) + 1) +
        ((ε1 + c * η + C * μ.real (Ioo 0 η)) / (1 - μ.real {0}) + c * η) := by
  intro z1 z2 h12 h12η hz1
  have hrc := rc_bound μ hμ0 L c β s η ε1 C hc hβ0 hβ1.le hη0.le hp0 u hu
    hlin hint κ heq
    (by
      intro y hy1 hy2
      have := hLuc y ⟨by linarith, by linarith⟩ s ⟨by linarith, by linarith⟩
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
      rw [Real.dist_eq] at this; exact this.le)
    (by
      intro x y hx1 hx2 hy1 hy2
      apply hC
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith)
  generalize hω0 : (ε1 + c * η + C * μ.real (Ioo 0 η)) / (1 - μ.real {0}) = ω0 at hrc ⊢
  have hlb := left_bound u c s η ω0 hc hη0.le hlin hrc
  have hR0 : 0 ≤ ε1 * ((Z + b) / (δ * μ.real (Ici δ)) + 1 / μ.real (Ici δ) + 1) := by
    have : 0 ≤ Z + b := by linarith
    positivity
  by_cases hz1s : z1 ≤ s
  · have := hlb z1 z2 h12 h12η.le hz1s
    linarith
  · push Not at hz1s
    have hω1 : 0 ≤ ω0 + c * η := by
      have := hrc s le_rfl (by linarith); have := abs_nonneg (u s - u s)
      nlinarith [mul_nonneg hc hη0.le]
    have hz1Z : z1 ≤ Z := le_trans (le_abs_self z1) hz1
    have hrb := right_bound μ hμ0 L β s Z (z2 - z1) ε1 (ω0 + c * η) δ hβ0 hβ1
      hε1.le hω1 hδ hp (by linarith) (by linarith) u hu hint κ heq
      (by
        intro z hz hzZ
        have := hLuc (z + (z2 - z1)) ⟨by linarith, by linarith⟩ z ⟨by linarith, by linarith⟩
          (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
        rw [Real.dist_eq] at this; exact this.le)
      (by
        intro w hw
        exact hlb w (w + (z2 - z1)) (by linarith) (by linarith) hw.le)
      z1 hz1s.le hz1Z
    rw [show z1 + (z2 - z1) = z2 by ring] at hrb
    have : ε1 * ((z1 - s) / (δ * μ.real (Ici δ)) + 1 / μ.real (Ici δ) + 1) ≤
        ε1 * ((Z + b) / (δ * μ.real (Ici δ)) + 1 / μ.real (Ici δ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ hε1.le
      have : (z1 - s) / (δ * μ.real (Ici δ)) ≤ (Z + b) / (δ * μ.real (Ici δ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      linarith
    linarith

theorem equicont_core (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Iio 0) = 0)
    (hpos : 0 < μ (Ioi 0)) (L : ℝ → ℝ) (hL : Continuous L) (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (β : ℕ → ℝ) (hβ : ∀ n, 0 ≤ β n ∧ β n < 1) (s : ℕ → ℝ) (hs : ∀ n, -b ≤ s n ∧ s n ≤ b)
    (u : ℕ → ℝ → ℝ) (hu : ∀ n, Continuous (u n))
    (hlin : ∀ n x, x ≤ s n → u n x = u n (s n) + c * (s n - x))
    (hint : ∀ n z, Integrable (fun d => u n (z - d)) μ)
    (κ : ℕ → ℝ) (heq : ∀ n z, s n ≤ z → u n z = L z + β n * ∫ d, u n (z - d) ∂μ + κ n)
    (hosc : ∀ R, ∃ C, ∀ n x y, |x| ≤ R → |y| ≤ R → |u n x - u n y| ≤ C) :
    Equicontinuous u := by
  have hp0 := p0_lt_one μ hpos
  obtain ⟨δ, hδ, hp⟩ := exists_delta μ hpos
  intro x0
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨Z, hZ1, hZ2⟩ : ∃ Z : ℝ, b + 1 ≤ Z ∧ |x0| + 1 ≤ Z :=
    ⟨|x0| + b + 1, by linarith [abs_nonneg x0], by linarith⟩
  obtain ⟨C, hC⟩ := hosc (Z + 2)
  have hC0 : 0 ≤ C := by
    have := hC 0 0 0 (by simp; linarith) (by simp; linarith); simpa using this
  obtain ⟨q, hq, hq0, hq1⟩ : ∃ q, q = 1 - μ.real {0} ∧ 0 < q ∧ q ≤ 1 :=
    ⟨_, rfl, by linarith, by have : 0 ≤ μ.real {0} := measureReal_nonneg; linarith⟩
  obtain ⟨p, hpd⟩ : ∃ p, p = μ.real (Ici δ) := ⟨_, rfl⟩
  rw [← hpd] at hp
  obtain ⟨R, hR⟩ : ∃ R, R = (Z + b) / (δ * p) + 1 / p + 1 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    have : 0 ≤ Z + b := by linarith
    rw [hR]; positivity
  obtain ⟨ε1, hε1⟩ : ∃ ε1, ε1 = ε / (4 * (R + 1 / q + 1)) := ⟨_, rfl⟩
  have hε10 : 0 < ε1 := by rw [hε1]; positivity
  have hε1R : ε1 * (R + 1 / q + 1) = ε / 4 := by
    rw [hε1]; field_simp
  have hUC : UniformContinuousOn L (Icc (-(Z + 3)) (Z + 3)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hL.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δL, hδL, hLuc⟩ := hUC ε1 hε10
  obtain ⟨k, hk⟩ := small_Ioo μ (ε * q / (8 * (C + 1))) (by positivity)
  obtain ⟨η, hη⟩ : ∃ η, η = min (min 1 (δL / 2)) (min (1 / ((k:ℝ) + 1)) (ε * q / (8 * (c + 1)))) :=
    ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hηL : η < δL := by
    have : η ≤ δL / 2 := by rw [hη]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hηk : η ≤ 1 / ((k:ℝ) + 1) := by rw [hη]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hηc : η ≤ ε * q / (8 * (c + 1)) := by
    rw [hη]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hμη : μ.real (Ioo 0 η) ≤ ε * q / (8 * (C + 1)) := by
    refine le_trans ?_ hk
    exact measureReal_mono (Ioo_subset_Ioo_right hηk)
  have key := key_bound μ hμ0 hp0 L c b
  have h1 : c * η ≤ ε * q / 8 := by
    have : c * η ≤ c * (ε * q / (8 * (c + 1))) := mul_le_mul_of_nonneg_left hηc hc
    have : c * (ε * q / (8 * (c + 1))) ≤ ε * q / 8 := by
      rw [show c * (ε * q / (8 * (c + 1))) = (ε * q / 8) * (c / (c + 1)) by field_simp]
      have : c / (c + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : 0 ≤ ε * q / 8 := by positivity
      nlinarith
    linarith
  have h2 : C * μ.real (Ioo 0 η) ≤ ε * q / 8 := by
    have : C * μ.real (Ioo 0 η) ≤ C * (ε * q / (8 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hμη hC0
    have : C * (ε * q / (8 * (C + 1))) ≤ ε * q / 8 := by
      rw [show C * (ε * q / (8 * (C + 1))) = (ε * q / 8) * (C / (C + 1)) by field_simp]
      have : C / (C + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : 0 ≤ ε * q / 8 := by positivity
      nlinarith
    linarith
  have hTlt : ε1 * R + ((ε1 + c * η + C * μ.real (Ioo 0 η)) / q + c * η) < ε := by
    have hω0b : (ε1 + c * η + C * μ.real (Ioo 0 η)) / q ≤ ε1 / q + ε / 8 + ε / 8 := by
      rw [div_le_iff₀ hq0]
      have : ε1 / q * q = ε1 := by field_simp
      nlinarith
    have : ε1 * R + ε1 / q ≤ ε / 4 := by
      rw [← hε1R]; have : ε1 * (1 / q) = ε1 / q := by ring
      nlinarith
    have : c * η ≤ ε / 8 := by nlinarith
    linarith
  have key2 : ∀ n z1 z2, z1 ≤ z2 → z2 - z1 < η → |z1| ≤ Z → |u n z2 - u n z1| < ε := by
    intro n z1 z2 h12 h12η hz1
    have := key (β n) (s n) hc hb (hβ n).1 (hβ n).2 (hs n).1 (hs n).2 (u n) (hu n) (hlin n)
      (hint n) (κ n) (heq n) Z hZ1 C (fun x y hx hy => hC n x y hx hy) δ hδ (by rw [← hpd]; exact hp)
      ε1 η δL hε10 hη0 hη1 hηL hLuc z1 z2 h12 h12η hz1
    rw [← hpd, ← hR, ← hq] at this
    linarith
  have hball : ∀ᶠ y in 𝓝 x0, |y - x0| < η := by
    have := Metric.ball_mem_nhds x0 hη0
    filter_upwards [this] with y hy
    rwa [Metric.mem_ball, Real.dist_eq] at hy
  filter_upwards [hball] with y hy
  intro n
  rw [Real.dist_eq]
  rw [abs_lt] at hy
  rcases le_total x0 y with hxy | hxy
  · have := key2 n x0 y hxy (by linarith) (by linarith [le_abs_self x0, neg_abs_le x0])
    rw [abs_sub_comm]; exact this
  · exact key2 n y x0 hxy (by linarith)
      (by rw [abs_le]; constructor <;> linarith [neg_abs_le x0, le_abs_self x0])

end FLA_EQ

namespace FLA_EQ
open FeinbergLiang.ACOE
open scoped ENNReal NNReal

lemma vmeas {f : ℝ → ℝ≥0∞} (hf : ∀ x, f x ≠ ⊤) (hc : Continuous (fun x => (f x).toReal)) :
    Measurable f := by
  have : f = fun x => ENNReal.ofReal ((f x).toReal) := by
    funext x; rw [ENNReal.ofReal_toReal (hf x)]
  rw [this]; exact ENNReal.measurable_ofReal.comp hc.measurable

lemma glue_one (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (s S : ℝ) (hsS : s ≤ S)
    (hopt : IsDiscOptimal (inventoryMDP D)
      (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β)
    (hvf : ∀ x, vOpt (inventoryMDP D) β x ≠ ⊤)
    (hvc : Continuous (fun x => (vOpt (inventoryMDP D) β x).toReal))
    (U Ub : ℝ → ℝ≥0∞) (hUbm : Measurable Ub) (hUbint : ∀ x, ∫⁻ d, Ub (x - d) ∂D.μ ≠ ⊤)
    (hUUb : ∀ z w : ℝ, |z - w| ≤ 1 → U z ≤ Ub w) (hUbf' : ∀ x, Ub x ≠ ⊤)
    (huU : ∀ x, uRel (inventoryMDP D) β x ≤ U x) :
    Continuous (fun x => (uRel (inventoryMDP D) β x).toReal) ∧
    (∀ x, x ≤ s → (uRel (inventoryMDP D) β x).toReal =
      (uRel (inventoryMDP D) β s).toReal + D.cbar * (s - x)) ∧
    (∀ z, Integrable (fun d => (uRel (inventoryMDP D) β (z - d)).toReal) D.μ) ∧
    (∀ z, s ≤ z → (uRel (inventoryMDP D) β z).toReal =
      (∫ d, D.h (z - d) ∂D.μ) + β * ∫ d, (uRel (inventoryMDP D) β (z - d)).toReal ∂D.μ +
        (β - 1) * (mDisc (inventoryMDP D) β).toReal) := by
  obtain ⟨hcm, hker, hLc, hLconv, hL0, hLcoer, hDint, hgrow⟩ := inventory_basic D
  set M := inventoryMDP D with hM
  set v := vOpt M β with hv
  set m := mDisc M β with hm
  have hmle : ∀ x, m ≤ v x := fun x => iInf_le _ x
  have hmf : m ≠ ⊤ := ne_top_of_le_ne_top (hvf 0) (hmle 0)
  have hu_eq : ∀ x, (uRel M β x).toReal = (v x).toReal - m.toReal := by
    intro x; exact ENNReal.toReal_sub_of_le (hmle x) (hvf x)
  have hvm : Measurable v := vmeas hvf hvc
  obtain ⟨_, hT4⟩ := vDisc_stationary_eq M hcm (sSPolicy s S) (measurable_sSPolicy s S) β hβ.1
  have hfun : vDisc M (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β = v :=
    funext hopt
  have hpol : ∀ x, v x = M.cost x (sSPolicy s S x) +
      ENNReal.ofReal β * ∫⁻ d, v (x + (sSPolicy s S x : ℝ) - d) ∂D.μ := by
    intro x
    have := hT4 x
    rw [hfun] at this
    rw [this, hker x _ v hvm]
  have hcost : ∀ x (a : ℝ≥0), M.cost x a = ENNReal.ofReal
      (D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + ∫ d, D.h (x + a - d) ∂D.μ) := by
    intro x a; rfl
  have hvU : ∀ x, v x ≤ Ub x + m := by
    intro x
    have h1 : v x = uRel M β x + m := (tsub_add_cancel_of_le (hmle x)).symm
    rw [h1]
    gcongr
    exact le_trans (huU x) (hUUb x x (by simp))
  have hJfin : ∀ z, ∫⁻ d, v (z - d) ∂D.μ ≠ ⊤ := by
    intro z
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (fun d => hvU (z - d)))
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.2 ⟨hUbint z, hmf⟩
  have hshift : ∀ z, Measurable (fun d : ℝ => z - d) := fun z => measurable_const.sub measurable_id
  have hint : ∀ z, Integrable (fun d => (uRel M β (z - d)).toReal) D.μ := by
    intro z
    have hg : Integrable (fun d => (Ub (z - d)).toReal) D.μ :=
      integrable_toReal_of_lintegral_ne_top (hUbm.comp (hshift z)).aemeasurable (hUbint z)
    refine hg.mono' ?_ ?_
    · have : Continuous (fun d => (uRel M β (z - d)).toReal) := by
        have hc' : Continuous (fun x => (uRel M β x).toReal) := by
          have : (fun x => (uRel M β x).toReal) = fun x => (v x).toReal - m.toReal :=
            funext hu_eq
          rw [this]; exact hvc.sub continuous_const
        exact hc'.comp (continuous_const.sub continuous_id)
      exact this.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun d => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle : uRel M β (z - d) ≤ Ub (z - d) := le_trans (huU _) (hUUb _ _ (by simp))
      exact ENNReal.toReal_mono (hUbf' _) hle
  have hu_cont : Continuous (fun x => (uRel M β x).toReal) := by
    have : (fun x => (uRel M β x).toReal) = fun x => (v x).toReal - m.toReal := funext hu_eq
    rw [this]; exact hvc.sub continuous_const
  refine ⟨hu_cont, ?_, hint, ?_⟩
  ·
    have hlt : ∀ x, x < s → (v x).toReal = (D.K + D.cbar * S + ∫ d, D.h (S - d) ∂D.μ +
        (ENNReal.ofReal β * ∫⁻ d, v (S - d) ∂D.μ).toReal) - D.cbar * x := by
      intro x hx
      have hpx := hpol x
      have hφ : sSPolicy s S x = Real.toNNReal (S - x) := by simp [sSPolicy, hx]
      have hSx : 0 < S - x := by linarith
      have hco : ((Real.toNNReal (S - x) : ℝ≥0) : ℝ) = S - x := Real.coe_toNNReal _ hSx.le
      have hpos : (0 : ℝ≥0) < Real.toNNReal (S - x) := by simpa using hSx
      rw [hφ, hcost, if_pos hpos, hco] at hpx
      have e1 : ∀ d, x + (S - x) - d = S - d := fun d => by ring
      simp only [e1] at hpx
      have hfin2 : ENNReal.ofReal β * ∫⁻ d, v (S - d) ∂D.μ ≠ ⊤ := by
        intro htop; apply hvf x; rw [hpx, htop]; simp
      rw [hpx, ENNReal.toReal_add ENNReal.ofReal_ne_top hfin2,
        ENNReal.toReal_ofReal (by have := hL0 S; have := D.K_nonneg; have := D.cbar_pos; nlinarith)]
      ring
    have hclosed : IsClosed {x : ℝ | (v x).toReal = (D.K + D.cbar * S + ∫ d, D.h (S - d) ∂D.μ +
        (ENNReal.ofReal β * ∫⁻ d, v (S - d) ∂D.μ).toReal) - D.cbar * x} :=
      isClosed_eq hvc (continuous_const.sub (continuous_const.mul continuous_id))
    have hsub : Set.Iic s ⊆ {x : ℝ | (v x).toReal = (D.K + D.cbar * S + ∫ d, D.h (S - d) ∂D.μ +
        (ENNReal.ofReal β * ∫⁻ d, v (S - d) ∂D.μ).toReal) - D.cbar * x} := by
      rw [← closure_Iio]
      exact hclosed.closure_subset_iff.2 (fun x hx => hlt x hx)
    intro x hx
    rw [hu_eq, hu_eq, hsub hx, hsub (le_refl s : s ∈ Set.Iic s)]
    ring
  ·
    intro z hz
    have hpz := hpol z
    have hφ : sSPolicy s S z = 0 := by simp [sSPolicy, not_lt.2 hz]
    rw [hφ, hcost] at hpz
    simp only [lt_irrefl, if_false, NNReal.coe_zero, mul_zero, add_zero, zero_add] at hpz
    have hfin2 : ENNReal.ofReal β * ∫⁻ d, v (z - d) ∂D.μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJfin z)
    have hvz : (v z).toReal = (∫ d, D.h (z - d) ∂D.μ) +
        β * ∫ d, (v (z - d)).toReal ∂D.μ := by
      rw [hpz, ENNReal.toReal_add ENNReal.ofReal_ne_top hfin2, ENNReal.toReal_ofReal (hL0 z),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.1]
      congr 2
      exact (integral_toReal (f := fun d => v (z - d)) (hvm.comp (hshift z)).aemeasurable
          (Filter.Eventually.of_forall (fun d => lt_top_iff_ne_top.2 (hvf _)))).symm
    have hint_v : ∫ d, (v (z - d)).toReal ∂D.μ = ∫ d, (uRel M β (z - d)).toReal ∂D.μ + m.toReal := by
      have : (fun d => (v (z - d)).toReal) = fun d => (uRel M β (z - d)).toReal + m.toReal := by
        funext d; rw [hu_eq]; ring
      rw [this, integral_add (hint z) (integrable_const _), integral_const]
      simp
    rw [hu_eq, hvz, hint_v]
    ring

end FLA_EQ

namespace FLA_EQ
open FeinbergLiang.ACOE
open scoped ENNReal NNReal

lemma U_local_bound (U Ub : ℝ → ℝ≥0∞) (hUUb : ∀ z w : ℝ, |z - w| ≤ 1 → U z ≤ Ub w)
    (hUbf : ∀ x, Ub x ≠ ⊤) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x| ≤ R → (U x).toReal ≤ C := by
  set N : ℕ := ⌈R⌉₊ + 1
  refine ⟨∑ j ∈ Finset.Icc (-(N:ℤ)) N, (Ub j).toReal,
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg), ?_⟩
  intro x hx
  have hk1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hk2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hmem : ⌊x⌋ ∈ Finset.Icc (-(N:ℤ)) N := by
    rw [abs_le] at hx
    have hR : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    rw [Finset.mem_Icc]
    constructor
    · have : (-(N:ℤ) : ℝ) ≤ ⌊x⌋ := by push_cast [N]; linarith
      exact_mod_cast this
    · have : (⌊x⌋ : ℝ) ≤ (N : ℤ) := by push_cast [N]; linarith
      exact_mod_cast this
  have h1 : U x ≤ Ub ⌊x⌋ := hUUb x ⌊x⌋ (by rw [abs_le]; constructor <;> linarith)
  calc (U x).toReal ≤ (Ub ⌊x⌋).toReal := ENNReal.toReal_mono (hUbf _) h1
    _ ≤ ∑ j ∈ Finset.Icc (-(N:ℤ)) N, (Ub j).toReal :=
        Finset.single_le_sum (f := fun j : ℤ => (Ub j).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) hmem

end FLA_EQ

open FeinbergLiang.ACOE in
theorem solution (D : FeinbergLiang.ACOE.InventoryData) (α : ℕ → ℝ)
    (hα : FeinbergLiang.ACOE.IsDiscountSeq α)
    (hα0 : FeinbergLiang.ACOE.alphaStar D < (α 0 : EReal)) :
    (∀ n x, FeinbergLiang.ACOE.uRel (FeinbergLiang.ACOE.inventoryMDP D) (α n) x ≠ ⊤) ∧
    Equicontinuous (fun n x =>
      (FeinbergLiang.ACOE.uRel (FeinbergLiang.ACOE.inventoryMDP D) (α n) x).toReal) := by
  obtain ⟨hcm, hker, hLc, hLconv, hL0, hLcoer, hDint, hgrow⟩ := inventory_basic D
  have hαn : ∀ n, α n ∈ Set.Ico (α 0) 1 := fun n => ⟨hα.2.1 (Nat.zero_le n), (hα.1 n).2⟩
  have hαs : ∀ n, alphaStar D < (α n : EReal) := fun n =>
    lt_of_lt_of_le hα0 (EReal.coe_le_coe_iff.2 (hαn n).1)
  obtain ⟨b, U, Ub, hb, hUm, hUbm, hUf, hUbf, hUbint, hUUb, huU, hmb, hsSb⟩ :=
    inventory_uniform_bounds D (α 0) (hα.1 0) hα0
  have hI2 := fun n => inventory_discounted_structure D (α n) (hα.1 n) (hαs n)
  choose s S hsS hopt using fun n => (hI2 n).2.2.2.2
  have hfin : ∀ n x, uRel (inventoryMDP D) (α n) x ≠ ⊤ := by
    intro n x
    exact ne_top_of_le_ne_top ((hI2 n).1 x) tsub_le_self
  refine ⟨hfin, ?_⟩
  have hg := fun n => FLA_EQ.glue_one D (α n) (hα.1 n) (s n) (S n) (hsS n) (hopt n) (hI2 n).1
    (hI2 n).2.1 U Ub hUbm hUbint hUUb hUbf (huU (α n) (hαn n))
  have hsb : ∀ n, -b ≤ s n ∧ s n ≤ b := by
    intro n
    obtain ⟨h1, h2⟩ := hsSb (α n) (hαn n) (s n) (S n) (hsS n) (hopt n)
    exact ⟨h1, le_trans (hsS n) h2⟩
  refine FLA_EQ.equicont_core D.μ D.demand_nonneg D.demand_pos
    (fun y => ∫ d, D.h (y - d) ∂D.μ) hLc D.cbar b D.cbar_pos.le hb α
    (fun n => ⟨(hα.1 n).1, (hα.1 n).2⟩) s hsb
    (fun n x => (uRel (inventoryMDP D) (α n) x).toReal) (fun n => (hg n).1)
    (fun n => (hg n).2.1) (fun n => (hg n).2.2.1)
    (fun n => (α n - 1) * (mDisc (inventoryMDP D) (α n)).toReal) (fun n => (hg n).2.2.2) ?_
  intro R
  obtain ⟨C, hC0, hC⟩ := FLA_EQ.U_local_bound U Ub hUUb hUbf R
  refine ⟨C, fun n x y hx hy => ?_⟩
  have bx : (uRel (inventoryMDP D) (α n) x).toReal ≤ C :=
    le_trans (ENNReal.toReal_mono (hUf x) (huU (α n) (hαn n) x)) (hC x hx)
  have b_y : (uRel (inventoryMDP D) (α n) y).toReal ≤ C :=
    le_trans (ENNReal.toReal_mono (hUf y) (huU (α n) (hαn n) y)) (hC y hy)
  have : 0 ≤ (uRel (inventoryMDP D) (α n) x).toReal := ENNReal.toReal_nonneg
  have : 0 ≤ (uRel (inventoryMDP D) (α n) y).toReal := ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> linarith
